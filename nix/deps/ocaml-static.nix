{
  # Dependencies
  pkgsBuildBuild,
  ocamlPackages,

  # Librairies
  lib,
  stdenv,
}:

let
  binutils = pkgsBuildBuild.binutils;
  cc = pkgsBuildBuild.stdenv.cc;
in
ocamlPackages.overrideScope (
  _: prev:
  (lib.optionalAttrs (stdenv.hostPlatform != stdenv.targetPlatform) {
    # NOTE: We need a cross-compiled ocaml compiler.
    # cross-compiled because "host is not static" and "target is static"
    ocaml = prev.ocaml.overrideAttrs (old: {
      depsBuildBuild = (old.depsBuildBuild or [ ]) ++ [
        pkgsBuildBuild.ocaml
      ];

      postConfigure = (old.postConfigure or "") + ''
        sed -i \
          -e "s#^let asm = .*#let asm = {|${binutils}/bin/as|}#" \
          -e "s#^let ar = .*#let ar = {|${binutils}/bin/ar|}#" \
          -e "s#^let native_pack_linker = .*#let native_pack_linker = {|${binutils}/bin/ld -r -o |}#" \
          -e "s#gcc#${cc}/bin/gcc#g" \
          utils/config.generated.ml
      '';

      doCheck = false;
    });
  })
  // (lib.optionalAttrs stdenv.hostPlatform.isStatic {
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
