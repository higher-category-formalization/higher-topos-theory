module

import HigherToposTheory.Chapter6.PresheafRightAdjoints
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionLeftExact

/-!
# Examples: inverse images out of presheaf ∞-topoi

1. **Moving example.** For a small ∞-category `D` with finite limits and an ∞-topos `Y`, a
   small-colimit-preserving functor `F : 𝒫(D) ⟶ Y` whose restriction along the Yoneda
   embedding is left exact is a vertex of the shared `Fun^*(𝒫(D), Y)` (`funInverseImages`,
   HTT Definition 6.3.1.10). This uses the ∞-topos form of HTT Proposition 6.1.5.2 and the
   adjoint functor theorem for presheaf ∞-topoi.
2. **The two forms of `Fun^*` agree.** On ∞-topoi, the arbitrary-quasicategory
   `algebraicMorphisms` and the shared `funInverseImages` coincide; here for `𝒫(D)` and `Y`.
3. **A concrete instance.** For any small simplicial set `A`, the ∞-category `D = 𝒫(A)` of
   presheaves admits finite limits, so the Yoneda embedding `𝒫(A) ⟶ 𝒫(𝒫(A))` is left exact,
   and restriction along it is a categorical equivalence from `Fun^*(𝒫(𝒫(A)), 𝒫(𝒫(A)))` onto
   the left exact functors `𝒫(A) ⟶ 𝒫(𝒫(A))`. The outer `𝒫` is taken one universe up, since
   `𝒫(A)` is not small. In particular the identity of `𝒫(𝒫(A))` is a concrete vertex of
   `Fun^*(𝒫(𝒫(A)), 𝒫(𝒫(A)))`, obtained from Example 1.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u v

namespace HigherToposTheoryExamples.AlgebraicMorphismCategories

noncomputable section

/-- Example 1: colimit-preserving functors out of `𝒫(D)` with left exact restriction to `D`
are inverse images of geometric morphisms into any ∞-topos. -/
theorem mem_funInverseImages_of_yoneda {D : SSet.{u}} [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) {Y : SSet.{max (u + 1) v}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, v} Y) {F : PresheafAmbient.presheaves.{u, v} D ⟶ Y}
    (hF : PresheafAmbient.PreservesSmallColimits.{u} F)
    (hlex : IsLeftExact (PresheafAmbient.yoneda.{u, v} D ≫ F)) :
    (functorSimplicialSetVertexEquiv _ Y).symm F ∈
      (funInverseImages.{u, v} (PresheafAmbient.presheaves.{u, v} D) Y).obj (op ⦋0⦌) :=
  (mem_funInverseImages_symm_iff_exists_rightAdjoint_and_isLeftExact hY
    (InfinityToposIsSemitopos.isInfinityTopos_presheaves.{u, v} D) F).2
    ((isAlgebraicMorphismMap_presheaves_iff hD hY F).2 ⟨hF, hlex⟩)

/-- Example 2: on the presheaf ∞-topos `𝒫(D)` and an ∞-topos `Y`, the two forms of
`Fun^*(𝒫(D), Y)` are the same subcomplex of `Fun(𝒫(D), Y)`. -/
theorem funInverseImages_presheaves_eq {D : SSet.{u}} [D.Quasicategory]
    {Y : SSet.{max (u + 1) v}} (hY : IsInfinityTopos.{u, v} Y) :
    funInverseImages.{u, v} (PresheafAmbient.presheaves.{u, v} D) Y =
      algebraicMorphisms (PresheafAmbient.presheaves.{u, v} D) Y :=
  funInverseImages_eq_algebraicMorphisms hY
    (InfinityToposIsSemitopos.isInfinityTopos_presheaves.{u, v} D)

/-- Example 3a: the Yoneda embedding of the presheaf ∞-category `𝒫(A)` is left exact. -/
theorem isLeftExact_yoneda_presheaves (A : SSet.{u}) :
    IsLeftExact (PresheafAmbient.yoneda.{u + 1, v} (presheaves A)) :=
  isLeftExact_yoneda (admitsFiniteColimits_presheaves_op A)

/-- Example 3b: restriction along the Yoneda embedding of `𝒫(A)` identifies the inverse images
`𝒫(𝒫(A)) ⟶ 𝒫(𝒫(A))` with the left exact functors `𝒫(A) ⟶ 𝒫(𝒫(A))`. -/
theorem categoricalEquivalences_algebraicYonedaRestriction_presheaves (A : SSet.{u}) :
    SSet.categoricalEquivalences
      (algebraicYonedaRestriction.{u + 1, v} (admitsFiniteColimits_presheaves_op A)
        (PresheafAmbient.presheaves.{u + 1, v} (presheaves A))) :=
  categoricalEquivalences_algebraicYonedaRestriction (admitsFiniteColimits_presheaves_op A)
    (InfinityToposIsSemitopos.isInfinityTopos_presheaves.{u + 1, v} (presheaves A))

/-- Example 3c: a concrete vertex. The identity of `𝒫(𝒫(A))` lies in
`Fun^*(𝒫(𝒫(A)), 𝒫(𝒫(A)))`, by Example 1 applied with `D = 𝒫(A)`. -/
theorem id_mem_funInverseImages_presheaves (A : SSet.{u}) :
    (functorSimplicialSetVertexEquiv _ _).symm
        (𝟙 (PresheafAmbient.presheaves.{u + 1, v} (presheaves A))) ∈
      (funInverseImages.{u + 1, v} (PresheafAmbient.presheaves.{u + 1, v} (presheaves A))
        (PresheafAmbient.presheaves.{u + 1, v} (presheaves A))).obj (op ⦋0⦌) :=
  mem_funInverseImages_of_yoneda (admitsFiniteColimits_presheaves_op A)
    (InfinityToposIsSemitopos.isInfinityTopos_presheaves.{u + 1, v} (presheaves A))
    (F := 𝟙 _) (fun q hq ↦ (Category.comp_id q).symm ▸ hq)
    (by rw [Category.comp_id]; exact isLeftExact_yoneda_presheaves A)

/-- The actual coherent interval has distinct vertices. Transport its forward isomorphism
through the double-opposite identification and apply the opposite homotopy-category comparison
to these two distinct vertices, rather than only testing an identity isomorphism. -/
example :
    let j := (SSet.opFunctorCompOpFunctorIso.app SSet.coherentIso.{u}).inv
    let a := j.app (op ⦋0⦌) SSet.coherentIso.x₀
    let b := j.app (op ⦋0⦌) SSet.coherentIso.x₁
    a ≠ b ∧ Nonempty (HomotopyCategory.mk (SSet.opObjEquiv a) ≅
      HomotopyCategory.mk (SSet.opObjEquiv b)) := by
  intro j a b
  let : SSet.coherentIso.{u}.KanComplex := coherentIso_kanComplex
  let : SSet.coherentIso.{u}.op.Quasicategory := quasicategory_op
  let : SSet.coherentIso.{u}.op.op.Quasicategory := quasicategory_op
  let : ((SSet.opFunctor ⋙ SSet.opFunctor).obj SSet.coherentIso.{u}).Quasicategory :=
    inferInstanceAs SSet.coherentIso.{u}.op.op.Quasicategory
  let e := SSet.coherentIso.hom.map j
  let : IsIso (HomotopyCategory.homMk e) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨SSet.coherentIso.invStructHom.map j⟩
  refine ⟨?_, op_nonempty_iso_homotopyCategory (Z := SSet.coherentIso.{u}.op)
    ⟨asIso (HomotopyCategory.homMk e)⟩⟩
  intro h
  exact coherentIso_x₀_ne_x₁ ((mono_iff_injective (j.app (op ⦋0⦌))).1
    ((NatTrans.mono_iff_mono_app j).1 inferInstance _) h)

end

end HigherToposTheoryExamples.AlgebraicMorphismCategories
