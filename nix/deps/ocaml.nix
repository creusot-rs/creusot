{
  callPackage,
  lib,
  path,
  sha256,
  version,
}:

let
  ocamlNixpkgs = path + "/pkgs/development/compilers/ocaml/generic.nix";
  versionParts = lib.splitString "." version;
in
callPackage (import ocamlNixpkgs {
  inherit sha256;

  major_version = builtins.elemAt versionParts 0;
  minor_version = builtins.elemAt versionParts 1;
  patch_version = builtins.elemAt versionParts 2;
}) { }
