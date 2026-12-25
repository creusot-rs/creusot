{
  # Dependencies
  buildPackages,
  pkgs,

  # Previous overlay
  cvc5,

  # Librairies
  fetchFromGitHub,
  fetchurl,
  lib,
  stdenv,

  # Pins
  sha256,
  version,
}:

let
  cadical = (pkgs.cadical.override { version = "2.1.3"; }).overrideAttrs { doCheck = false; };

  libpoly = pkgs.libpoly.overrideAttrs (old: {
    version = "0.2.1";
    src = fetchFromGitHub {
      owner = "SRI-CSL";
      repo = "libpoly";
      tag = "v0.2.1";
      hash = "sha256-uDWDio+RzJrgGKbWfT6S6voaJrJR0PzPfyr+33dr0ds=";
    };

    cmakeFlags = [
      "-DLIBPOLY_BUILD_PYTHON_API=0"
      "-DLIBPOLY_BUILD_STATIC=${if stdenv.hostPlatform.isStatic then "0" else "1"}"
    ];

    postPatch = lib.optionalString stdenv.hostPlatform.isStatic ''
      sed -i '77,105d' src/CMakeLists.txt
    '';
  });

  symfpu = pkgs.symfpu.overrideAttrs {
    version = "1.2.0";
    src = fetchFromGitHub {
      owner = "martin-cs";
      repo = "symfpu";
      tag = "symfpu-1.2.0-dual-license";
      hash = "sha256-ho0tLWFlPozq5hD+qX6AQiCPxUuRPwnXe9dEfzXwSY0=";
    };
    patches = [
      (fetchurl {
        url = "https://raw.githubusercontent.com/cvc5/cvc5/refs/tags/cvc5-1.5.0/cmake/deps-utils/symfpu-0001-fix-conversions-for-experimental-formats.patch";
        hash = "sha256-5zDbTY9bMD2/N45v5WC4qSlcRPLb8XgbkyCHtQdPCp8=";
      })
      (fetchurl {
        url = "https://raw.githubusercontent.com/cvc5/cvc5/refs/tags/cvc5-1.5.0/cmake/deps-utils/symfpu-0002-fix-unpacked-exponent-width-for-small-formats.patch";
        hash = "sha256-Z1tRzSrGEpdVUWAztptOpAMGkJxXKoN/OwJzWpdJH5s=";
      })
      (fetchurl {
        url = "https://raw.githubusercontent.com/cvc5/cvc5/refs/tags/cvc5-1.5.0/cmake/deps-utils/symfpu-0003-define-cvc5-patch-level.patch";
        hash = "sha256-h1qsz1lPaxAZnX/2z59M20F4AC8ysKaU57r9z6TR7E0=";
      })
      (fetchurl {
        url = "https://raw.githubusercontent.com/cvc5/cvc5/refs/tags/cvc5-1.5.0/cmake/deps-utils/symfpu-0004-fix-convert-float-to-sbv-precondition.patch";
        hash = "sha256-VmkfaT7++8Slb+kQqpgXPMbO9uBUENKVlj9Lf4OAES4=";
      })
    ];
  };

  toolchain = pkgs.writeText "cvc5-toolchain.cmake" ''
    set(CMAKE_C_COMPILER ${stdenv.cc}/bin/${stdenv.cc.targetPrefix}cc)
    set(CMAKE_CXX_COMPILER ${stdenv.cc}/bin/${stdenv.cc.targetPrefix}c++)
  '';

in
stdenv.mkDerivation (
  {
    inherit (cvc5) meta pname;
    inherit version;

    src = fetchFromGitHub {
      owner = "cvc5";
      repo = "cvc5";
      rev = "cvc5-${version}";
      hash = sha256;
    };

    nativeBuildInputs = with buildPackages; [
      cmake
      (python3.withPackages (ps: [
        ps.pyexpect
        ps.pyparsing
      ]))
      pkg-config
    ];

    buildInputs = with pkgs; [
      cadical
      gmp
      libedit
      libpoly
      mpfr
      symfpu
    ];

    cmakeFlags = [
      "-DCMAKE_BUILD_TYPE=Unrestricted"
      "-DCMAKE_TOOLCHAIN_FILE=${toolchain}"
      "-DENABLE_GPL=1"

      "-DBUILD_SHARED_LIBS=${if stdenv.hostPlatform.isStatic then "0" else "1"}"

      "-DENABLE_ASAN=0"
      "-DENABLE_UBSAN=0"
      "-DENABLE_TSAN=0"
      "-DENABLE_ASSERTIONS=0"
      "-DENABLE_DEBUG_SYMBOLS=0"
      "-DENABLE_MUZZLE=0"
      "-DENABLE_SAFE_MODE=0"
      "-DENABLE_STABLE_MODE=0"
      "-DENABLE_STATISTICS=1"
      "-DENABLE_TRACING=0"
      "-DENABLE_UNIT_TESTING=0"
      "-DENABLE_VALGRIND=0"
      "-DENABLE_AUTO_DOWNLOAD=0"
      "-DUSE_PYTHON_VENV=0"
      "-DENABLE_IPO=0"

      "-DENABLE_CLANG_TIDY=0"
      "-DENABLE_COVERAGE=0"
      "-DENABLE_DEBUG_CONTEXT_MM=0"
      "-DENABLE_PROFILING=0"
      "-DTREAT_WARNING_AS_ERROR=0"
      "-DNO_GLOBAL_POLY_CTX=0"

      "-DUSE_CLN=0"
      "-DUSE_COCOA=0"
      "-DUSE_CRYPTOMINISAT=0"
      "-DUSE_EDITLINE=0"
      "-DUSE_GLPK=0"
      "-DUSE_KISSAT=0"
      "-DUSE_MPFR=1"
      "-DUSE_POLY=1"
      "-DUSE_NORMALIZ=0"

      "-DBUILD_BINDINGS_PYTHON=0"
      "-DBUILD_BINDINGS_JAVA=0"

      "-DBUILD_DOCS=0"
      "-DBUILD_DOCS_GA=0"

      "-DBUILD_GMP=0"
      "-DBUILD_CLN=0"

      "-DSKIP_COMPRESS_DEBUG=0"
      "-DSKIP_SET_RPATH=0"
      "-DUSE_DEFAULT_LINKER=1"
    ];

    installPhase = ''
      install -Dm755 bin/cvc5 $out/bin/cvc5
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
