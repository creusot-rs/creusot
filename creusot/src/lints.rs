mod experimental_types;
mod result_param;
mod trusted;
mod unchecked_unsafe;
mod unspecified_function;

use rustc_lint::LintStore;
use rustc_macros::Diagnostic;
use rustc_session::Session;
use rustc_span::{Span, Symbol};

pub(crate) use result_param::RESULT_PARAM;
pub(crate) use unchecked_unsafe::UNCHECKED_UNSAFE;
pub(crate) use unspecified_function::UNSPECIFIED_FUNCTION;

use crate::validate;

// Diagnostics for creusot's lints.
#[derive(Debug, Diagnostic)]
pub(crate) enum Diagnostics {
    #[diag("used the `#[trusted]` attribute")]
    TrustedAttribute,
    /// Usually lints are emitted by implementing lint passes with the `impl_lint_pass!` macro.
    ///
    /// Since the lint is emmited at a "weird" time (during translation to
    /// fmir), we cannot do this, so this structure will be used with the
    /// `TyCtxt::emit_node_span_lint` function.
    #[diag("calling unspecified function `{$name}` will yield an impossible precondition")]
    UnspecifiedFunction {
        /// Name of the function
        name: Symbol,
        /// Location of the call
        #[label("function called here")]
        span: Span,
    },
    #[diag("support for trait objects (dyn) is limited and experimental")]
    DynExperimental,
    #[diag(
        "`result` used as a parameter name. It is confusing because it is also the default name of the function's result"
    )]
    ResultParam,
    #[diag("the safety of this function can't be guaranteed")]
    UncheckedUnsafe,
}

pub fn register_lints(_sess: &Session, store: &mut LintStore) {
    store.register_lints(&[
        experimental_types::EXPERIMENTAL,
        unspecified_function::UNSPECIFIED_FUNCTION,
        trusted::TRUSTED_CODE,
        result_param::RESULT_PARAM,
        unchecked_unsafe::UNCHECKED_UNSAFE,
    ]);
    store.register_late_lint_pass(Box::new(move |_| Box::new(validate::GhostValidate::default())));
    store.register_late_lint_pass(Box::new(move |_| Box::new(experimental_types::Experimental {})));
    store.register_late_lint_pass(Box::new(move |_| Box::new(trusted::TrustedCode {})));
}
