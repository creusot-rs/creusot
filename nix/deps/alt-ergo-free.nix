{
  # Dependencies
  ocamlPackages,

  # Previous overlay
  alt-ergo-free,

  # Librairies
  fetchurl,
  lib,
  stdenv,
  writeText,

  # Pins
  sha256,
  version,
}:

let
  ocplib-simplex = ocamlPackages.ocplib-simplex_0_4.overrideAttrs {
    postPatch = lib.optionalString stdenv.hostPlatform.isStatic ''
      sed -i 's|^opt:.*$|opt: src/$(LIBNAME).cma src/$(LIBNAME).cmxa|' Makefile.in
      sed -i '/archive(native, plugin)/d' Makefile.in
    '';
  };
in
alt-ergo-free.overrideAttrs (
  old:
  let
    inputs = [
      ocplib-simplex
    ]
    ++ builtins.filter (p: p != ocamlPackages.ocplib-simplex_0_4) (
      old.buildInputs ++ (old.propagatedBuildInputs or [ ])
    );
  in
  {
    inherit version;

    src = fetchurl {
      url = "https://github.com/OCamlPro/alt-ergo/releases/download/v${version}-free/alt-ergo-${version}-free.tar.gz";
      hash = sha256;
    };

    buildInputs = inputs;
    propagatedBuildInputs = lib.optionals (!stdenv.hostPlatform.isStatic) inputs;

    configureFlags = lib.optionals (stdenv.hostPlatform.isStatic && !stdenv.hostPlatform.isDarwin) [
      "--static"
    ];

    postPatch = lib.optionalString stdenv.hostPlatform.isStatic ''
      cp ${writeText "configure" ''
        sed "1d" configure.ml > configure.compiled.ml
        ocamlopt -I +unix unix.cmxa configure.compiled.ml -o configure.native
        exec ./configure.native "$@"
      ''} configure

      sed -i 's/include Dynlink/include DummyDL/' src/lib/util/myDynlink.ml
      sed -i '/FmSimplexPlugin.cmxs/d' src/plugins/fm-simplex/dune
    '';
  }
  // lib.optionalAttrs stdenv.hostPlatform.isStatic {
    outputs = [ "out" ];
    meta = old.meta // {
      outputsToInstall = [ "out" ];
    };

    allowedReferences = [ "out" ];
    allowedRequisites = [ "out" ];
  }
)
