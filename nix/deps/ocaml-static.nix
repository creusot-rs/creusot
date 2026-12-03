{
  # Dependencies
  pkgsBuildBuild,
  ocamlPackages,

  # Librairies
  lib,
  stdenv,
}:

let
  as = if stdenv.buildPlatform.isDarwin then pkgsBuildBuild.stdenv.cc else pkgsBuildBuild.binutils;
  ar = if stdenv.buildPlatform.isDarwin then pkgsBuildBuild.cctools else pkgsBuildBuild.binutils;
  cc = pkgsBuildBuild.stdenv.cc;
  ld = if stdenv.buildPlatform.isDarwin then pkgsBuildBuild.ld64 else pkgsBuildBuild.binutils;
in
ocamlPackages.overrideScope (
  _: prev:
  (lib.optionalAttrs (stdenv.hostPlatform != stdenv.targetPlatform) {
    # NOTE: This is the build-time compiler (pkgsStatic.buildPackages.ocamlPackages.ocaml)
    # This compiler is used to build tools that run during the build (e.g. findlib, menhir, ppx).
    # This compiler must not be cross-compiled: bytecode artefacts expect target-specific stubs (e.g. dllunixbyt-<target>-<runtime-id>.so).
    ocaml =
      let
        nativeStdenv = stdenv.override { targetPlatform = stdenv.hostPlatform; };
      in
      (prev.ocaml.override { stdenv = nativeStdenv; }).overrideAttrs (old: {
        depsBuildBuild = (old.depsBuildBuild or [ ]) ++ [
          pkgsBuildBuild.ocaml
        ];

        postConfigure = (old.postConfigure or "") + ''
          sed -i \
            -e "s#^let asm = .*#let asm = {|${as}/bin/as|}#" \
            -e "s#^let ar = .*#let ar = {|${ar}/bin/ar|}#" \
            -e "s#^let native_pack_linker = .*#let native_pack_linker = {|${ld}/bin/ld -r -o |}#" \
            -e "s#gcc#${cc}/bin/gcc#g" \
            utils/config.generated.ml
        '';

        doCheck = false;
      });
  })
  // (lib.optionalAttrs stdenv.hostPlatform.isStatic {
    # NOTE: This is the target compiler (pkgsStatic.ocamlPackages.ocaml)
    # This compiler is used to build tools for the final target platform (e.g. alt-ergo).
    ocaml = prev.ocaml.overrideAttrs (old: {
      preConfigure =
        (old.preConfigure or "")
        + lib.optionalString stdenv.hostPlatform.isDarwin ''
          AS="${stdenv.cc}/bin/${stdenv.cc.targetPrefix}cc -c"
          ASPP="${stdenv.cc}/bin/${stdenv.cc.targetPrefix}cc -c"
        '';

      PARTIALLD = lib.optionalString stdenv.hostPlatform.isDarwin "${stdenv.cc}/bin/${stdenv.cc.targetPrefix}ld -r";

      doCheck = false;
    });

    # NOTE: Debug info are required for alcotest's tests to succeed.
    # However, they are disabled when ocaml is compiled with "supports_shared_libraries: false"
    alcotest = prev.alcotest.overrideAttrs { doCheck = false; };
    mdx = prev.mdx.overrideAttrs { doCheck = false; };

    ppx_deriving = prev.ppx_deriving.overrideAttrs (old: {
      postPatch = ": > src/dune";
      doCheck = false;
    });
  })
)
