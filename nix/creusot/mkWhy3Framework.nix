{
  # Dependencies
  creusot,
  pkgsStatic,

  # Librairies
  symlinkJoin,
  writeTextFile,
}:

# Arguments
{
  isFree,
}:
let
  solvers =
    with pkgsStatic.creusot;
    (if isFree then [ alt-ergo-free ] else [ creusot.alt-ergo ])
    ++ [
      creusot.colibri2
      cvc4
      cvc5
      creusot.why3
      creusot.why3find
      z3
    ];

  why3json = writeTextFile {
    destination = "/why3find.json";
    name = "why3find.json";
    text = builtins.readFile ../../why3find.json;
  };

  creusotWhy3Conf = writeTextFile {
    destination = "/creusot_why3.conf";
    name = "creusot_why3.conf";
    text = builtins.readFile ../../creusot-install/creusot_why3.conf;
  };
in
symlinkJoin {
  name = "creusot-why3";
  paths = solvers ++ [
    why3json
    creusotWhy3Conf
  ];
  postBuild = "ln -s $out $out/creusot";

  passthru = builtins.listToAttrs (
    map (drv: {
      name = drv.pname;
      value = drv;
    }) solvers
  );
}
