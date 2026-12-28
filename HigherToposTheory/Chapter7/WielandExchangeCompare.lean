module

public import HigherToposTheory.Chapter7.WielandExchangeNormalized
public import HigherToposTheory.Chapter7.WielandExchangeEndpoint

/-!
# Comparing a cycle with its conjugate modulo left translation

The prism joins the identity to right multiplication by the reflection.
An invariant test map absorbs the extra left translation in conjugation.
-/

public section
open CategoryTheory SSet

namespace HigherToposTheory.WielandTower.Exchange

/-- For a cycle modulo left translation, the normalized prism gives an explicit
boundary between the cycle and its conjugate. Using the next degree of the
complex shape includes degree zero. -/
theorem compare {i : ℕ} (x : Chain i)
    (hx : orbitEq (x ≫ C.d i ((ComplexShape.down ℕ).next i)) 0) :
    orbitEq x ((x ≫ (norm prism).hom i (i + 1) ≫ C.d (i + 1) i) + x ≫ (N conjMap).f i) := by
  intro V q hq
  have hz := descend (j := i) hx V q hq
  simp only [Category.assoc, Limits.zero_comp] at hz
  have ht : (N conjMap).f i ≫ q = (N (act (· * t))).f i ≫ q := by
    have h : N conjMap = N (act (· * t)) ≫ N (L t) := by
      rw [endpoint]
      exact (normalizedChainComplexFunctorObj R).map_comp _ _
    rw [h, HomologicalComplex.comp_f, Category.assoc, hq]
  have he := (norm prism).comm i
  have hi : normalizedChainComplexMap (𝟙 (E S)) R = 𝟙 C :=
    (normalizedChainComplexFunctorObj R).map_id _
  rw [HomologicalComplex.congr_hom hi i, HomologicalComplex.id_f,
    prevD_eq _ (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl),
    dNext_eq_dFrom_fromNext] at he
  have hh := congrArg (fun f : C.X i ⟶ C.X i => x ≫ f ≫ q) he
  simp only [Category.id_comp, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
    HomologicalComplex.dFrom, fromNext, AddMonoidHom.mk'_apply] at hh
  unfold C at hz
  rw [hz, zero_add] at hh
  simpa only [Preadditive.add_comp, Category.assoc, ht] using hh

end HigherToposTheory.WielandTower.Exchange
