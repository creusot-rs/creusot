pins: final: prev:
let
  ocamlPackages = prev.ocamlPackages.overrideScope (_: {
    ocaml = final.callPackage ./ocaml.nix pins.ocaml;
  });
in
{
  ocamlPackages = final.callPackage ./ocaml-static.nix {
    inherit (prev) lib ocamlPackages;
  };

  creusot = prev.creusot or { } // {
    alt-ergo = final.callPackage ./alt-ergo.nix pins.alt-ergo;
    alt-ergo-free = final.callPackage ./alt-ergo-free.nix pins.alt-ergo-free;

    colibri2 = final.callPackage ./colibri2.nix pins.colibri2;

    cvc4 = final.callPackage ./cvc4.nix pins.cvc4;
    cvc5 = final.callPackage ./cvc5.nix pins.cvc5;

    why3 = final.callPackage ./why3.nix pins.why3;
    why3find = final.callPackage ./why3find.nix pins.why3find;

    z3 = final.callPackage ./z3.nix pins.z3;
  };
}
