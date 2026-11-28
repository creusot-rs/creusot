{
  # Dependencies
  autoreconfHook,
  ocamlPackages,

  # Librairies
  fetchFromGitHub,
  fetchurl,
  lib,
  stdenv,
  writeText,

  # Pins
  sha256,
  version,
}:

let
  ocplib-simplex_0_4 = stdenv.mkDerivation rec {
    pname = "ocplib-simplex";
    version = "0.4.1";

    src = fetchFromGitHub {
      owner = "OCamlPro";
      repo = pname;
      rev = "v${version}";
      hash = "sha256-bhlTBpJg031x2lUjwuVrhQgOGmDLW/+0naN8wRjv6i4=";
    };

    nativeBuildInputs = [
      autoreconfHook
    ]
    ++ (with ocamlPackages; [
      ocaml
      findlib
    ]);

    installFlags = [ "LIBDIR=$(OCAMLFIND_DESTDIR)" ];

    createFindlibDestdir = true;
  };
in
ocamlPackages.buildDunePackage rec {
  pname = "alt-ergo-free";
  inherit version;

  src = fetchurl {
    url = "https://github.com/OCamlPro/alt-ergo/releases/download/v${version}-free/alt-ergo-${version}-free.tar.gz";
    hash = sha256;
  };

  sourceRoot = ".";

  nativeBuildInputs = [ ocamlPackages.menhir ];

  buildInputs = with ocamlPackages; [
    camlzip
    cmdliner
    dune-build-info
    dune-configurator
    num
    ocplib-simplex_0_4
    psmt2-frontend
    seq
    stdlib-shims
    zarith
  ];

  configureFlags = lib.optional stdenv.hostPlatform.isStatic [ "--static" ];

  postPatch = lib.optional stdenv.hostPlatform.isStatic ''
    cp ${writeText "configure" ''
      sed "1d" configure.ml > configure.compiled.ml
      ocamlopt -I +unix unix.cmxa configure.compiled.ml -o configure.native
      exec ./configure.native "$@"
    ''} configure

    sed -i 's/include Dynlink/include DummyDL/' src/lib/util/myDynlink.ml
    sed -i '/FmSimplexPlugin.cmxs/d' src/plugins/fm-simplex/dune
  '';

  meta = {
    description = "High-performance theorem prover and SMT solver";
    homepage = "https://alt-ergo.ocamlpro.com/";
    license = lib.licenses.cecill-c;
  };
}
