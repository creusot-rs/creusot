{
  # Dependencies
  ocamlPackages,

  # Previous overlay
  alt-ergo,

  # Librairies
  darwin,
  fetchurl,
  lib,
  stdenv,

  # Pins
  sha256,
  version,
}:

let
  pname = "alt-ergo";
  src = fetchurl {
    url = "https://github.com/OCamlPro/alt-ergo/releases/download/v${version}/alt-ergo-${version}.tbz";
    hash = sha256;
  };
in

let
  alt-ergo-lib = ocamlPackages.buildDunePackage {
    inherit version src;
    pname = "alt-ergo-lib";

    nativeBuildInputs = with ocamlPackages; [ crunch ];
    propagatedBuildInputs = with ocamlPackages; [
      camlzip
      dolmen_loop
      dune-build-info
      fmt
      ocplib-simplex
      ppx_blob
      ppx_deriving
      seq
      stdlib-shims
      zarith
    ];
  };

  alt-ergo-parsers = ocamlPackages.buildDunePackage {
    inherit version src;
    pname = "alt-ergo-parsers";

    nativeBuildInputs = with ocamlPackages; [ menhir ];
    propagatedBuildInputs = with ocamlPackages; [
      alt-ergo-lib
      psmt2-frontend
    ];
  };

  inputs = with ocamlPackages; [
    alt-ergo-lib
    alt-ergo-parsers
    cmdliner
    dune-site
    fmt
  ];
in
ocamlPackages.buildDunePackage (
  {
    inherit pname version src;
    inherit (alt-ergo) nativeBuildInputs;

    outputs = [ "out" ];
    meta = alt-ergo.meta // {
      outputsToInstall = [ "out" ];
    };

    buildInputs = inputs;
    propagatedBuildInputs = lib.optionals (!stdenv.hostPlatform.isStatic) inputs;

    # NOTE: This set of patches avoids the use of nukeReferences
    postPatch = lib.optionalString stdenv.hostPlatform.isStatic ''
      sed -i '/dune-site/d; /AltErgoSites/d' src/bin/common/dune
      sed -i '/^(generate_sites_module/,$d' src/bin/common/dune

      sed -i 's/AltErgoSites.Sites.plugins/[]/' src/bin/common/config.ml
      sed -i 's/AltErgoSites.Sites.preludes/[ Filename.concat (Filename.dirname (Filename.dirname Sys.executable_name)) "share\/alt-ergo\/preludes" ]/' src/bin/common/config.ml
      sed -i 's/AltErgoSites.Plugins.Plugins.load plugin/ignore plugin/' src/bin/common/config.ml

      sed -i 's/include Dynlink/include DummyDL/' src/bin/common/myDynlink.ml

      sed -i '/^(plugin/,$d' src/plugins/fm-simplex/dune
      sed -i 's/ABWhy3Plugin.cmxs//' src/plugins/AB-Why3/dune
    '';

    postInstall = lib.optional stdenv.hostPlatform.isStatic ''
      rm -rf $out/lib
    '';

    postFixup = lib.optional stdenv.hostPlatform.isStatic ''
      rm -rf $out/nix-support
    '';
  }
  // lib.optionalAttrs stdenv.hostPlatform.isStatic {
    allowedReferences = [ "out" ];
    allowedRequisites = [ "out" ];
  }
)
