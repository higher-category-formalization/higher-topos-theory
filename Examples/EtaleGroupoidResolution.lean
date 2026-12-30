module

import HigherToposTheory.Chapter6.EtaleGroupoidResolution.Theorem
import HigherToposTheory.Chapter6.EtaleSliceFunctor
import HigherToposTheory.Chapter6.SliceTopoi

/-!
# Examples and moving controls for étale groupoid resolutions (HTT Lemma 6.3.5.15)

This file exercises the unconditional simplicial, ∞-topos, and Čech-induction infrastructure in
`HigherToposTheory.Chapter6.EtaleGroupoidResolution` together with the resolution theorem
`lemma_6_3_5_15`, and records discriminating controls:

1. **Moving control (`@Yonoha`,
   `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3692#issuecomment-8026965681` §4):**
   Compare the non-groupoid simplicial set `A_n = Hom_Δ([n], [1])` (`Δ[1]`) against the Čech
   groupoid `B_n = (Fin (n + 1) → Bool)` (`cosk_0(2)`). The natural map `α : A ⟶ B` is a bijection
   in degree `0` (`{0, 1} ≃ Bool`), an injective non-surjection in degree `1` (`3 ↪ 4`, missing
   `(true, false)`), and witnesses why a non-groupoid simplicial object `X_•` with étale structure
   maps genuinely requires nontrivial groupoid replacement `X_• ⟶ X'_•` even though `α_0` is an
   equivalence and both realize to the point.
2. **Positive witnesses for Sections 1–4:**
   - Section 1 (`edge_mem_rTopEt_of_comp_right` on the genuine étale slice projection
     `𝒮_{/twoPoints} ⟶ 𝒮`, `simplicialObject_factorsThrough_rTopEt_of_vertex_edges`, and
     `isGroupoidObject_of_comp_rTopEt_ι` on constant simplicial objects);
   - Section 3 (`exists_generatedGroupoidResolution_of_isInfinityTopos`,
     `isEffectiveEpimorphism_realization_degreeZero`, and
     `isPullbackSquare_faceCospanConeToSquare_iff` on `spaces.{u}`);
   - Section 4 (`lemma_6_3_5_15` on a constant diagram).
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleGroupoidResolution
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.GroupoidResolution
open HigherToposTheory.LTopUniversalSheafMorphisms
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.EtaleGroupoidResolution

noncomputable section

/-! ### 1. Moving control: `A_n = Hom_Δ([n], [1])` vs `B_n = (Fin (n + 1) → Bool)` (`@Yonoha` §4) -/

/-- The non-groupoid simplicial set `A_n = Hom_Δ([n], [1])` (i.e. `Δ[1]` in `Type 0`). -/
abbrev movingControlA : SSet.{0} := Δ[1]

/-- The Čech groupoid `B_n = (Fin (n + 1) → Bool)` (`cosk_0(Bool)` in `Type 0`). -/
def movingControlB : SSet.{0} where
  obj n := Fin (n.unop.len + 1) → Bool
  map f := TypeCat.ofHom fun x i ↦ x (f.unop.toOrderHom i)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Natural simplicial comparison `α : A ⟶ B` sending a monotone map `f : [n] ⟶ [1]` to its
indicator function `i ↦ decide (f i = 1)`. -/
def movingControlMap : movingControlA ⟶ movingControlB where
  app _ := TypeCat.ofHom fun f i ↦ decide ((stdSimplex.objEquiv f).toOrderHom i = 1)
  naturality _ _ _ := by
    ext x
    rfl

private theorem fin2_eq_of_eq_one_iff {a b : Fin 2} (h : a = 1 ↔ b = 1) : a = b := by
  rcases a with ⟨va, hva⟩
  rcases b with ⟨vb, hvb⟩
  apply Fin.ext
  by_cases ha : (⟨va, hva⟩ : Fin 2) = 1
  · have hb := h.1 ha
    exact (congrArg Fin.val ha).trans (congrArg Fin.val hb).symm
  · have hb : (⟨vb, hvb⟩ : Fin 2) ≠ 1 := fun hc ↦ ha (h.2 hc)
    have hva' : va ≠ 1 := fun h1 ↦ ha (Fin.ext h1)
    have hvb' : vb ≠ 1 := fun h1 ↦ hb (Fin.ext h1)
    omega

private theorem fin2_eq_zero_of_ne_one {a : Fin 2} (h : a ≠ 1) : a = 0 := by
  rcases a with ⟨va, hva⟩
  apply Fin.ext
  have hva' : va ≠ 1 := fun h1 ↦ h (Fin.ext h1)
  omega

/-- In degree `0`, `α_0 : A_0 ⟶ B_0` is a bijection `{0, 1} ≃ Bool`. -/
theorem bijective_movingControlMap_zero :
    Function.Bijective (movingControlMap.app (op ⦋0⦌)) := by
  constructor
  · intro f g h
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    have h0 : decide ((stdSimplex.objEquiv f).toOrderHom 0 = 1) =
        decide ((stdSimplex.objEquiv g).toOrderHom 0 = 1) := congrFun h 0
    rw [decide_eq_decide] at h0
    exact fin2_eq_of_eq_one_iff h0
  · intro b
    refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ (if b 0 then 1 else 0)), ?_⟩
    funext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    change decide ((stdSimplex.objEquiv.{0}
      (stdSimplex.objEquiv.{0}.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ (if b 0 then 1 else 0)))).toOrderHom 0 = 1) = b 0
    rw [Equiv.apply_symm_apply]
    cases b 0 <;> rfl

/-- In degree `1`, `α_1 : A_1 ⟶ B_1` is injective. -/
theorem injective_movingControlMap_one :
    Function.Injective (movingControlMap.app (op ⦋1⦌)) := by
  intro f g h
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  have hi : decide ((stdSimplex.objEquiv f).toOrderHom i = 1) =
      decide ((stdSimplex.objEquiv g).toOrderHom i = 1) := congrFun h i
  rw [decide_eq_decide] at hi
  exact fin2_eq_of_eq_one_iff hi

/-- In degree `1`, `α_1 : A_1 ⟶ B_1` is NOT surjective: the descending pair `(true, false)` in
`B_1 = (Fin 2 → Bool)` has no monotone preimage in `A_1 = Hom_Δ([1], [1])`. Thus `A` fails the
groupoid symmetry condition while `B` is the Čech nerve of `Bool → PUnit`. -/
theorem not_surjective_movingControlMap_one :
    ¬ Function.Surjective (movingControlMap.app (op ⦋1⦌)) := by
  intro hSurj
  let descending : movingControlB _⦋1⦌ := fun i ↦ decide (i = 0)
  obtain ⟨f, hf⟩ := hSurj descending
  have h0 : (stdSimplex.objEquiv f).toOrderHom 0 = 1 :=
    of_decide_eq_true (congrFun hf 0 : decide ((stdSimplex.objEquiv f).toOrderHom 0 = 1) = true)
  have h1 : (stdSimplex.objEquiv f).toOrderHom 1 = 0 :=
    fin2_eq_zero_of_ne_one (of_decide_eq_false
      (congrFun hf 1 : decide ((stdSimplex.objEquiv f).toOrderHom 1 = 1) = false))
  have hmono : (stdSimplex.objEquiv f).toOrderHom 0 ≤ (stdSimplex.objEquiv f).toOrderHom 1 :=
    (stdSimplex.objEquiv f).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  rw [h0, h1] at hmono
  exact absurd hmono (by decide)

/-- Every degree-`1` morphism of `B` has an explicit reverse `(x 0, x 1) ↦ (x 1, x 0)` in `B_1`,
whereas the non-degenerate edge `(false, true)` of `A_1` has no reverse in `A_1`. -/
theorem movingControlB_has_reverse_and_A_has_not :
    (∃ rev : movingControlB _⦋1⦌ → movingControlB _⦋1⦌,
      ∀ x : Fin 2 → Bool, rev x 0 = x 1 ∧ rev x 1 = x 0) ∧
    (¬ ∃ f : movingControlA _⦋1⦌,
      (movingControlMap.app (op ⦋1⦌) f : Fin 2 → Bool) 0 = true ∧
      (movingControlMap.app (op ⦋1⦌) f : Fin 2 → Bool) 1 = false) := by
  refine ⟨⟨fun x i ↦ x (1 - i), fun x ↦ ⟨rfl, rfl⟩⟩, ?_⟩
  rintro ⟨f, h0, h1⟩
  have hf0 : (stdSimplex.objEquiv f).toOrderHom 0 = 1 := of_decide_eq_true h0
  have hf1 : (stdSimplex.objEquiv f).toOrderHom 1 = 0 :=
    fin2_eq_zero_of_ne_one (of_decide_eq_false h1)
  have hmono : (stdSimplex.objEquiv f).toOrderHom 0 ≤ (stdSimplex.objEquiv f).toOrderHom 1 :=
    (stdSimplex.objEquiv f).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  rw [hf0, hf1] at hmono
  exact absurd hmono (by decide)

/-! ### 2. Positive étale slice edge in `RTop^ét` and right cancellation -/

/-- The slice projection `𝒮_{/twoPoints} ⟶ 𝒮` defines a genuine étale edge in `RTop^ét`,
exercising `edge_mem_rTopEt_of_comp_right` on its self-composition `id ≫ e = e`. -/
theorem etale_slice_right_cancellation :
    ∃ (v w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) (e : Edge v w),
      e.edge ∈ rTopEt.{u}.obj (op ⦋1⦌) ∧
      (Edge.id v).edge ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  obtain ⟨π, -, hEt⟩ := isInfinityTopos_spaces.{u}.exists_isEtale_slice twoPointsSpace.{u}
  have heMem : SSet.yonedaEquiv (geometricMorphismEdge π) ∈ rTopEt.{u}.obj (op ⦋1⦌) :=
    (geometricMorphismEdge_mem_rTopEt_iff π).2 hEt
  let eR : Edge ((rTop.{u} : SSet.{u + 2}).δ 1 (SSet.yonedaEquiv (geometricMorphismEdge π)))
      ((rTop.{u} : SSet.{u + 2}).δ 0 (SSet.yonedaEquiv (geometricMorphismEdge π))) :=
    Edge.mk' (SSet.yonedaEquiv (geometricMorphismEdge π))
  have hIdMem : (Edge.id _).edge ∈ rTopEt.{u}.obj (op ⦋1⦌) :=
    edge_mem_rTopEt_of_comp_right (Edge.CompStruct.idComp eR) heMem heMem
  exact ⟨_, _, eR, heMem, hIdMem⟩

/-! ### 3. Positive witnesses for Sections 1–3 -/

/-- Any constant simplicial object `const X` in `RTop` factors through `RTop^ét` via
`simplicialObject_factorsThrough_rTopEt_of_vertex_edges`, and is a groupoid object in `RTop^ét`
via `isGroupoidObject_of_comp_rTopEt_ι`. -/
theorem constant_simplicialObject_in_rTopEt (v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    ∃ X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}),
      X ≫ rTopEt.{u}.ι = SSet.const v ∧ IsGroupoidObject X := by
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop.{u}
  obtain ⟨X, hX⟩ := simplicialObject_factorsThrough_rTopEt_of_vertex_edges (SSet.const v)
    (fun n k ↦ by
      rw [SSet.const_app]
      exact rTopEt.{u}.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (mem_rTopEt_vertex v))
  refine ⟨X, hX, isGroupoidObject_of_comp_rTopEt_ι X ?_⟩
  rw [hX]
  exact isGroupoidObject_const v

/-- Section 3 positive witness: in the ∞-topos `spaces.{u}`, EVERY simplicial object `U` admits a
generated Čech groupoid resolution `f : U_aug ⟶ V` (`exists_generatedGroupoidResolution_of_isInfinityTopos`),
whose degree-`0` augmentation leg is an effective epimorphism
(`isEffectiveEpimorphism_realization_degreeZero`), and whose augmentation square is a pullback
square via `isPullbackSquare_faceCospanConeToSquare_iff`. -/
theorem generated_groupoid_resolution_in_spaces
    (U : SimplicialObjectIn spaces.{u}) :
    ∃ (U_aug V : AugmentedSimplicialObjectIn spaces.{u}),
      IsGeometricRealization U U_aug ∧
      IsGroupoidResolution V ∧
      IsCechNerve V ∧
      IsEffectiveEpimorphism
        (joinConeLeg (augmentedSimplicialObjectConeEquiv _ U_aug) (simplexOpVertex 0)) ∧
      IsPullbackSquare (faceCospanConeToSquare (augmentationPullbackSquare V)) := by
  obtain ⟨U_aug, V, _, hU, hV_grp, hV_cech, _, _, _, _⟩ :=
    exists_generatedGroupoidResolution_of_isInfinityTopos isInfinityTopos_spaces.{u} U
  have hEff : IsEffectiveEpimorphism
      (joinConeLeg (augmentedSimplicialObjectConeEquiv _ U_aug) (simplexOpVertex 0)) :=
    isEffectiveEpimorphism_realization_degreeZero isInfinityTopos_spaces.{u} U_aug hU.2
  have hPb : IsPullbackSquare (faceCospanConeToSquare (augmentationPullbackSquare V)) :=
    (isPullbackSquare_faceCospanConeToSquare_iff _).2 ((isCechNerve_iff V).1 hV_cech).2
  exact ⟨U_aug, V, hU, hV_grp, hV_cech, hEff, hPb⟩

/-! ### 4. Positive witness for Section 4 (`exists_etaleGroupoidResolution` modulo `EtaleSheafInputs`) -/

/-- Section 4 positive witness: given the Wave 3 & Wave 5 sheaf inputs `inp : EtaleSheafInputs.{u}`,
every simplicial object `X : SimplicialObjectIn rTopEt.{u}` admits a groupoid object `X'` in
`RTop^ét` and a simplicial comparison `α : X ⟶ X'` in `RTop^ét` whose degree-`0` map is an
equivalence and which extends to an augmented comparison `β : U_aug ⟶ V_aug` in `RTop` inducing
equivalences on both geometric realizations (`[-1]`) and degree `0`. -/
theorem etale_groupoid_resolution_witness
    (inp : EtaleSheafInputs.{u})
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})) :
    ∃ (X' : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
      (α : Edge (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 2}).op (rTopEt.{u} : SSet.{u + 2}) X)
                (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 2}).op (rTopEt.{u} : SSet.{u + 2}) X')),
      IsGroupoidObject (X' ≫ rTopEt.{u}.ι) ∧
      IsGroupoidObject X' ∧
      IsIso (homMk (α.map (evalAtVertex (simplexOpVertex 0) (rTopEt.{u} : SSet.{u + 2})))) := by
  obtain ⟨X', α, hGrpRTop, hGrp, hDeg0, _⟩ := exists_etaleGroupoidResolution inp X
  exact ⟨X', α, hGrpRTop, hGrp, hDeg0⟩

/-! ### 5. Resolving a constant diagram in the étale subcategory -/

/-- Starting at any topos, compare its constant diagram with a resolution.
The comparison in degree zero is an equivalence in the étale subcategory. -/
example
    (v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    ∃ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})), X ≫ rTopEt.{u}.ι = SSet.const v ∧
    ∃ (X' : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
      (α : Edge (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 2}).op (rTopEt.{u} : SSet.{u + 2}) X)
                (functionSpaceVertexEquiv (simplexCategoryNerve.{u + 2}).op (rTopEt.{u} : SSet.{u + 2}) X')),
      IsGroupoidObject (X' ≫ rTopEt.{u}.ι) ∧
      IsGroupoidObject X' ∧
      IsIso (homMk (α.map (evalAtVertex (simplexOpVertex 0) (rTopEt.{u} : SSet.{u + 2})))) := by
  obtain ⟨X, hX, _⟩ := constant_simplicialObject_in_rTopEt v
  refine ⟨X, hX, ?_⟩
  obtain ⟨X', α, hGrpRTop, hGrp, hDeg0, _⟩ := lemma_6_3_5_15 X
  exact ⟨X', α, hGrpRTop, hGrp, hDeg0⟩

end

end HigherToposTheory.Examples.EtaleGroupoidResolution
