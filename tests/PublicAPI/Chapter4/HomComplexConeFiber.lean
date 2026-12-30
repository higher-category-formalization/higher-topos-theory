module

import HigherToposTheory

open HigherToposTheory.HomComplexConeFiber

-- Hom complexes out of a mapping cone (HTT 4.4.5.1 input, Hub #4097)
example : List Lean.Name := [
  ``coneCochainSigned,
  ``coneCochainSigned_δ,
  ``fibHom,
  ``homConeIso,
  ``homConeIso_hom_f_fst,
  ``homConeIso_hom_f_descCochain,
  ``homComplexPrecomp,
  ``homComplexPostcomp,
  ``fibHomFst,
  ``fibHomMap,
  ``homConeIso_hom_fibHomFst,
  ``homConeIso_hom_naturality,
  ``ext_cochain_to_mappingCocone,
  ``coconeCochainSigned,
  ``coconeCochainSigned_δ,
  ``fibHomCov,
  ``homCoconeIso,
  ``homCoconeIso_hom_f_apply,
  ``fibHomCovFst,
  ``fibHomCovMap,
  ``homCoconeIso_hom_fibHomCovFst,
  ``homCoconeIso_hom_naturality]
