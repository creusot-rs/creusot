// "known good" versions and URLs for downloading binary releases

// NOTE: when ugrading a binary to a newer version:
// - update its [FOO_VERSION] below
// - update its URL in each [URLS] block below
// - update the SHA256 hash for each binary accordingly (use e.g. sha256sum to compute it)

// tools without binary releases
pub const WHY3_VERSION: &'static str = "1.8.2"; // For the real version, see creusot-deps.opam
pub const WHY3_CONFIG_MAGIC_NUMBER: &'static str = "14";
pub const WHY3FIND_VERSION: &'static str = "1.3.0"; // For the real version, see creusot-deps.opam
// tools with binary releases
pub const ALTERGO_VERSION: &'static str = "2.6.5";
pub const Z3_VERSION: &'static str = "5.5.0";
pub const CVC4_VERSION: &'static str = "1.8";
pub const CVC5_VERSION: &'static str = "1.4.1";
pub const COLIBRI2_VERSION: &'static str = "0.7.1";

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub const URLS: Urls = Urls {
    altergo: Some(Url {
        url: "https://github.com/OCamlPro/alt-ergo/releases/download/v2.6.5/alt-ergo-v2.6.5-x86_64-linux-musl",
        sha256: "3bc59972fedd570da07c0a3b9a9e778f7c20050edecb1a1ce3290d63f64a20d3",
    }),
    z3: Some(Url {
        url: "https://github.com/Z3Prover/z3/releases/download/z3-5.5.0/z3-5.5.0-x64-glibc-2.43.zip",
        sha256: "fad139a681b8cbf5bb3a26e910238235b4a7a6e4dff592e76dc15321f128740e",
    }),
    cvc4: Some(Url {
        url: "https://github.com/CVC4/CVC4-archived/releases/download/1.8/cvc4-1.8-x86_64-linux-opt",
        sha256: "d38a79cf984592785eda41ec888d94ca107ac1f13058740238041e28c8472e51",
    }),
    cvc5: Some(Url {
        url: "https://github.com/cvc5/cvc5/releases/download/cvc5-1.4.1/cvc5-Linux-x86_64-static-gpl.zip",
        sha256: "d0b54324ec2129697975da8753767fd255309947b87832917d32a78da7d16666",
    }),
    colibri2: Some(Url {
        url: "https://git.frama-c.com/api/v4/projects/879/packages/generic/colibri2/0.7.1/colibri2-0.7.1-x86_64-linux-static",
        sha256: "4201192af0efc5ac49c814745ca3e1eaf3998478083942018acce44834898a33",
    }),
};

#[cfg(all(target_os = "linux", target_arch = "aarch64"))]
pub const URLS: Urls = Urls {
    // Alt-Ergo publishes no aarch64-linux binary: it is built with opam.
    altergo: None,
    z3: Some(Url {
        url: "https://github.com/Z3Prover/z3/releases/download/z3-5.5.0/z3-5.5.0-arm64-glibc-2.38.zip",
        sha256: "ea6cab8160d549d7e558f82f3ab0465ce2abb5d3acb53b2b846c44c02f1b9461",
    }),
    // CVC4 is archived upstream (last release 2020) and never shipped an
    // aarch64-linux binary. CVC5 supersedes it.
    cvc4: None,
    cvc5: Some(Url {
        url: "https://github.com/cvc5/cvc5/releases/download/cvc5-1.4.1/cvc5-Linux-arm64-static-gpl.zip",
        sha256: "e6cac10f5b80177b21ef56660ea580120fb8b614ceacc8ba8907c0fcfd9a1e7c",
    }),
    // Colibri2 only publishes an x86_64-linux binary: it is built with opam.
    colibri2: None,
};

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
pub const URLS: Urls = Urls {
    // Alt-Ergo stopped publishing aarch64-macos in version 2.6.5. It is now build with opam.
    altergo: None,
    z3: Some(Url {
        url: "https://github.com/Z3Prover/z3/releases/download/z3-5.5.0/z3-5.5.0-arm64-osx-13.3.zip",
        sha256: "ee0afc8a316653cf3b81a6aeb715d69fe910b761465d2e9f0d8d42de2e6bc44b",
    }),
    // CVC4 only has a macos x86_64 binary; we rely on rosetta for compatibility
    cvc4: Some(Url {
        url: "https://github.com/CVC4/CVC4-archived/releases/download/1.8/cvc4-1.8-macos-opt",
        sha256: "b8a0b8714dd947aa46182402d9caba27d3d696041e17704884bc3d8510066527",
    }),
    cvc5: Some(Url {
        url: "https://github.com/cvc5/cvc5/releases/download/cvc5-1.4.1/cvc5-macOS-arm64-static-gpl.zip",
        sha256: "9b3c16e9853475108db2022ba0882e57df60f93d888d148c246a819ce4716eef",
    }),
    // Colibri2 only publishes an x86_64-linux binary: it is built with opam.
    colibri2: None,
};

/// A `None` field means: no binary release of that prover exists for this
/// platform. `creusot-install` then builds it with opam if it knows the opam
/// package (see `opam_package` in `creusot-install`), or else skips it with a
/// message; install it by other means (opam, distro package, from source) and
/// pass `--external <TOOL>`.
pub struct Urls {
    pub altergo: Option<Url>,
    pub z3: Option<Url>,
    pub cvc4: Option<Url>,
    pub cvc5: Option<Url>,
    pub colibri2: Option<Url>,
}

pub struct Url {
    pub url: &'static str,
    pub sha256: &'static str,
}
