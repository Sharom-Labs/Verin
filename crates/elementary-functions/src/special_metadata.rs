//! The hooks of the generated special-notation catalogue. No hook is needed
//! to resolve names; this metadata is read only for a used head or fingerprint.

use verin_kernel::{ConstructRule, NotationMetadata, PropertyValue, RuleOutcome};

use crate::{ENCLOSURE, POINT_ENCLOSURE, TOTAL, enclosure, error_functions, integrals};

pub(super) fn metadata(name: &str) -> NotationMetadata {
    macro_rules! entry {
        ($enclosure:ident, $construct:expr $(, $key:expr => $value:expr)*) => {{
            static PROPERTIES: &[(&str, PropertyValue)] = &[
                (ENCLOSURE, PropertyValue::Native(enclosure::$enclosure)),
                $(($key, $value),)*
            ];
            NotationMetadata { construct: $construct, facts: None, properties: PROPERTIES }
        }};
    }
    macro_rules! unary {
        ($enclosure:ident, $construct:expr) => {
            entry!($enclosure, $construct, POINT_ENCLOSURE => PropertyValue::Native(enclosure::$enclosure))
        };
    }
    macro_rules! entire {
        ($enclosure:ident, $construct:expr) => {
            entry!($enclosure, $construct,
                POINT_ENCLOSURE => PropertyValue::Native(enclosure::$enclosure),
                TOTAL => PropertyValue::Flag(true))
        };
    }
    macro_rules! erf {
        ($enclosure:ident, $complement:expr, $theorem:literal, $reflection:literal $(, $other:literal, $rotation:literal)?) => {{
            let construct: ConstructRule = |c| {
                let result = error_functions::zero_rule(c, $complement)?;
                if matches!(result, RuleOutcome::Replace(_)) {
                    c.cite($theorem);
                    return Ok(result);
                }
                let result = error_functions::reflection(c, $complement, $reflection)?;
                $(if matches!(result, RuleOutcome::Keep) {
                    return error_functions::imaginary_argument(c, $other, $rotation);
                })?
                Ok(result)
            };
            NotationMetadata {
                facts: Some(error_functions::infer),
                ..entire!($enclosure, Some(construct))
            }
        }};
    }
    macro_rules! grouped {
        ($enclosure:ident, $construct:ident) => {{
            static PROPERTIES: &[(&str, PropertyValue)] = &[(
                crate::GROUPED_ENCLOSURE,
                PropertyValue::Native(enclosure::$enclosure),
            )];
            NotationMetadata {
                construct: Some(crate::hypergeometric_notation::$construct),
                facts: None,
                properties: PROPERTIES,
            }
        }};
    }
    use crate::bessel::{HalfFamily, cylindrical_half};
    use crate::orthogonal_polynomials::{self, Family};
    macro_rules! polynomial {
        ($kind:ident) => {
            NotationMetadata {
                construct: Some(|c| orthogonal_polynomials::construct(c, Family::$kind)),
                facts: None,
                properties: &[],
            }
        };
    }
    match name {
        "chebyshev_first_kind" => polynomial!(T),
        "chebyshev_second_kind" => polynomial!(U),
        "hermite_physicists" => polynomial!(H),
        "hermite_probabilists" => polynomial!(He),
        "legendre" => polynomial!(Legendre),
        "associated_legendre" => polynomial!(Associated),
        "laguerre" => polynomial!(Laguerre),
        "gegenbauer" => polynomial!(Gegenbauer),
        "jacobi_polynomial" => polynomial!(Jacobi),
        "spherical_harmonic" => polynomial!(Harmonic),
        "bernoulli_polynomial" => polynomial!(Bernoulli),
        "airy_ai" => {
            entry!(airy_ai, Some(|c| crate::bessel::airy_origin(c, false)), TOTAL => PropertyValue::Flag(true))
        }
        "airy_bi" => {
            entry!(airy_bi, Some(|c| crate::bessel::airy_origin(c, true)), TOTAL => PropertyValue::Flag(true))
        }
        "hankel_first_kind" => entry!(
            hankel_first_kind, None,
            crate::FIRST_PARTIAL_ENCLOSURE => PropertyValue::Native(enclosure::hankel_first_order)
        ),
        "hankel_second_kind" => entry!(
            hankel_second_kind, None,
            crate::FIRST_PARTIAL_ENCLOSURE => PropertyValue::Native(enclosure::hankel_second_order)
        ),
        "spherical_bessel_first_kind" => entry!(
            spherical_bessel_first_kind, None,
            crate::FIRST_PARTIAL_ENCLOSURE => PropertyValue::Native(enclosure::spherical_j_order)
        ),
        "spherical_bessel_second_kind" => entry!(
            spherical_bessel_second_kind, None,
            crate::FIRST_PARTIAL_ENCLOSURE => PropertyValue::Native(enclosure::spherical_y_order)
        ),
        "bessel_first_kind" => entry!(
            bessel_first_kind, Some(crate::bessel::cylindrical_j),
            crate::FIRST_PARTIAL_ENCLOSURE => PropertyValue::Native(enclosure::cylindrical_j_order)
        ),
        "bessel_second_kind" => entry!(
            bessel_second_kind, Some(|c| cylindrical_half(c, HalfFamily::Y)),
            crate::FIRST_PARTIAL_ENCLOSURE => PropertyValue::Native(enclosure::cylindrical_y_order)
        ),
        "modified_bessel_first_kind" => {
            entry!(
                modified_bessel_first_kind,
                Some(|c| cylindrical_half(c, HalfFamily::I)),
                crate::FIRST_PARTIAL_ENCLOSURE => PropertyValue::Native(enclosure::cylindrical_i_order)
            )
        }
        "modified_bessel_second_kind" => {
            entry!(
                modified_bessel_second_kind, Some(|c| cylindrical_half(c, HalfFamily::K)),
                crate::FIRST_PARTIAL_ENCLOSURE => PropertyValue::Native(enclosure::cylindrical_k_order)
            )
        }
        "beta_function" => entry!(beta_function, Some(crate::beta_notation::complete)),
        "beta_incomplete" => entry!(beta_incomplete, Some(crate::beta_notation::incomplete)),
        "beta_incomplete_regularized" => entry!(
            beta_incomplete_regularized,
            Some(crate::beta_notation::regularized)
        ),
        "hypergeometric" => grouped!(hypergeometric, construct_hypergeometric),
        "appell_f1" => grouped!(appell_f1, construct_appell),
        "complementary_error_function" => erf!(
            complementary_error_function,
            true,
            "Verin.Rules.complementaryErrorFunctionZero",
            "Verin.Rules.complementaryErrorFunctionReflection"
        ),
        "error_function" => erf!(
            error_function,
            false,
            "Verin.Rules.errorFunctionZero",
            "Verin.Rules.errorFunctionOdd",
            "imaginary_error_function",
            "Verin.Rules.errorFunctionImaginaryArgument"
        ),
        "imaginary_error_function" => erf!(
            imaginary_error_function,
            false,
            "Verin.Rules.imaginaryErrorFunctionZero",
            "Verin.Rules.imaginaryErrorFunctionOdd",
            "error_function",
            "Verin.Rules.imaginaryErrorFunctionImaginaryArgument"
        ),
        "cosine_integral" => unary!(cosine_integral, None),
        "exponential_integral" => unary!(exponential_integral, None),
        "fresnel_cosine" => entire!(
            fresnel_cosine,
            Some(|c| integrals::zero(c, "Verin.Rules.fresnelCosineZero"))
        ),
        "fresnel_sine" => entire!(
            fresnel_sine,
            Some(|c| integrals::zero(c, "Verin.Rules.fresnelSineZero"))
        ),
        "gamma_function" => NotationMetadata {
            facts: Some(crate::gamma::infer),
            ..entry!(
                gamma_function,
                Some(crate::gamma::construct),
                POINT_ENCLOSURE => PropertyValue::Native(enclosure::gamma_function),
                verin_core_functions::DEFINED_WHERE_NONZERO =>
                    PropertyValue::Native(crate::gamma::nonzero_where_defined)
            )
        },
        "log_gamma" => unary!(log_gamma, Some(crate::gamma::log_construct)),
        "polygamma" => entry!(polygamma, Some(crate::gamma::polygamma_construct)),
        "gamma_lower" => entry!(
            gamma_lower,
            Some(|c| crate::gamma::incomplete_at_zero(c, false))
        ),
        "gamma_upper" => entry!(
            gamma_upper, Some(|c| crate::gamma::incomplete_at_zero(c, true)),
            crate::FIRST_PARTIAL_ENCLOSURE => PropertyValue::Native(enclosure::upper_shape_at_integer)
        ),
        "generalized_exponential_integral" => entry!(generalized_exponential_integral, None),
        "hyperbolic_cosine_integral" => unary!(hyperbolic_cosine_integral, None),
        "hyperbolic_sine_integral" => entire!(
            hyperbolic_sine_integral,
            Some(|c| integrals::zero(c, "Verin.Rules.hyperbolicSineIntegralZero"))
        ),
        "logarithmic_integral" => unary!(
            logarithmic_integral,
            Some(|c| integrals::zero(c, "Verin.Rules.logarithmicIntegralTendstoZero"))
        ),
        "elliptic_integral_first_kind" => entry!(
            elliptic_integral_first_kind,
            Some(|c| crate::elliptic_notation::construct(c, false))
        ),
        "elliptic_integral_second_kind" => entry!(
            elliptic_integral_second_kind,
            Some(|c| crate::elliptic_notation::construct(c, true))
        ),
        "elliptic_integral_third_kind" => entry!(
            elliptic_integral_third_kind,
            Some(crate::elliptic_notation::construct_third),
            crate::FIRST_PARTIAL_ENCLOSURE => PropertyValue::Native(enclosure::elliptic_third_partial)
        ),
        "jacobi_sn" => entry!(jacobi_sn, Some(crate::elliptic_notation::construct_jacobi)),
        "jacobi_cn" => entry!(jacobi_cn, Some(crate::elliptic_notation::construct_jacobi)),
        "jacobi_dn" => entry!(jacobi_dn, Some(crate::elliptic_notation::construct_jacobi)),
        "jacobi_amplitude" => entry!(
            jacobi_amplitude,
            Some(crate::elliptic_notation::construct_jacobi)
        ),
        "lerch_transcendent" => entry!(
            lerch_transcendent, Some(crate::lerch_notation::construct),
            crate::FIRST_PARTIAL_ENCLOSURE => PropertyValue::Native(enclosure::lerch_order_partial)
        ),
        "polylog" => entry!(
            polylog,
            Some(crate::polylog_notation::construct),
            crate::FIRST_PARTIAL_ENCLOSURE => PropertyValue::Native(enclosure::polylog_order_partial)
        ),
        "zeta_function" => entry!(
            zeta_function,
            Some(crate::zeta_notation::construct),
            crate::FIRST_PARTIAL_ENCLOSURE => PropertyValue::Native(enclosure::zeta_order_partial)
        ),
        "sine_integral" => entire!(
            sine_integral,
            Some(|c| integrals::zero(c, "Verin.Rules.sineIntegralZero"))
        ),
        _ => unreachable!("special notation {name} has no metadata"),
    }
}
