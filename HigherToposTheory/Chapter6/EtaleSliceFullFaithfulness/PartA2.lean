module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartA1
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits HomotopicalAlgebra
  MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Classical Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.EtaleSliceFullFaithfulness

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 4c-3: Global Part A evaluation equivalence over `sliceBase X` -/

section PartAGlobal

/-- If `p : E ⟶ B` is a right fibration and `P : E _⦋0⦌ → Prop` is backward-closed along edges of
`E` (`Edge x y → P y → P x`), then `(componentSubcomplex E P).ι ≫ p` is a right fibration. -/
private theorem isRightFibration_componentSubcomplex {E B : SSet.{v}} {p : E ⟶ B}
    (hp : IsRightFibration p) {P : E _⦋0⦌ → Prop}
    (hBack : ∀ {x y : E _⦋0⦌}, Edge x y → P y → P x) :
    IsRightFibration ((componentSubcomplex E P).ι ≫ p) := by
  intro n i hi
  refine ⟨fun {f b} sq ↦ ?_⟩
  have hSqE : CommSq (f ≫ (componentSubcomplex E P).ι) (horn (n + 1) i).ι p b :=
    ⟨by rw [Category.assoc, sq.w]⟩
  obtain ⟨l⟩ := ((hp n i hi).sq_hasLift hSqE).exists_lift
  have hRange : Subcomplex.range l.l ≤ componentSubcomplex E P := by
    rw [range_le_componentSubcomplex_iff]
    intro t
    let j : Fin (n + 2) := stdSimplex.obj₀Equiv t
    have ht : t = stdSimplex.obj₀Equiv.symm j := (stdSimplex.obj₀Equiv.symm_apply_apply t).symm
    rw [ht]
    by_cases hIn : t ∈ (horn (n + 1) i).obj (op ⦋0⦌)
    · have hFac := ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_left (op ⦋0⦌)) ⟨t, hIn⟩
      change l.l.app (op ⦋0⦌) t = (componentSubcomplex E P).ι.app (op ⦋0⦌) (f.app (op ⦋0⦌) ⟨t, hIn⟩) at hFac
      rw [← ht, hFac]
      have hv0 := (mem_componentSubcomplex_iff.1 (f.app (op ⦋0⦌) ⟨t, hIn⟩).2) 0
      have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by decide
      rw [hid, op_id, E.map_id] at hv0; exact hv0
    · -- Only possible vertex not in `Λ^{n+1}_i` when `n = 0` and `i = 1`, i.e., `j = 0 < 1 = i`!
      have hi_mem : (stdSimplex.obj₀Equiv.symm i : (Δ[n + 1] : SSet.{v}) _⦋0⦌) ∈
          (horn (n + 1) i).obj (op ⦋0⦌) := by
        rw [horn_obj]
        intro hUniv
        have h0in : (0 : Fin (n + 2)) ∈ Set.range (stdSimplex.asOrderHom (stdSimplex.obj₀Equiv.symm i)) ∪ {i} := by
          rw [hUniv]; trivial
        rcases h0in with ⟨k, hk⟩ | hk
        · exact hi.ne (hk.symm)
        · exact hi.ne hk
      have hPi : P (l.l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
        have hFac := ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_left (op ⦋0⦌))
          ⟨stdSimplex.obj₀Equiv.symm i, hi_mem⟩
        change l.l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
          (componentSubcomplex E P).ι.app (op ⦋0⦌) (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm i, hi_mem⟩) at hFac
        rw [hFac]
        have hv0 := (mem_componentSubcomplex_iff.1 (f.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm i, hi_mem⟩).2) 0
        have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by decide
        rw [hid, op_id, E.map_id] at hv0; exact hv0
      -- Show `j ≤ i` (in fact `n = 0`, `i = 1`, `j = 0`)
      have hji : j ≤ i := by
        by_contra hlt
        push Not at hlt
        -- Then `0 ≠ j` and `0 ≠ i`, so `0 ∉ {j, i}`, contradicting `t ∉ horn (n+1) i`!
        apply hIn
        rw [horn_obj]
        intro hUniv
        have h0in : (0 : Fin (n + 2)) ∈ Set.range (stdSimplex.asOrderHom t) ∪ {i} := by
          rw [hUniv]; trivial
        rcases h0in with ⟨k, hk⟩ | hk
        · have hj0 : j = 0 := by
            have : stdSimplex.asOrderHom t k = j := by
              change (stdSimplex.objEquiv t).toOrderHom k = stdSimplex.obj₀Equiv t
              fin_cases k; rfl
            rw [← this, hk]
          rw [hj0] at hlt; exact Fin.not_lt_zero _ hlt
        · exact hi.ne hk
      let α : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
        SimplexCategory.Hom.mk ⟨fun k ↦ if k = 0 then j else i, fun k₁ k₂ hk ↦ by
          fin_cases k₁ <;> fin_cases k₂
          · exact le_rfl
          · exact hji
          · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hk)
          · exact le_rfl⟩
      let e : Edge (l.l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))
          (l.l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) :=
        Edge.mk (SSet.yonedaEquiv (stdSimplex.map α ≫ l.l))
          (by
            rw [delta_yonedaEquiv_local, ← Category.assoc]
            have h1 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.map α =
                SSet.const (stdSimplex.obj₀Equiv.symm j) := by
              apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
              apply stdSimplex.obj₀Equiv.injective; rfl
            rw [h1, SSet.const_comp, SSet.yonedaEquiv_const])
          (by
            rw [delta_yonedaEquiv_local, ← Category.assoc]
            have h0 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.map α =
                SSet.const (stdSimplex.obj₀Equiv.symm i) := by
              apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
              apply stdSimplex.obj₀Equiv.injective; rfl
            rw [h0, SSet.const_comp, SSet.yonedaEquiv_const])
      exact hBack e hPi
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift l.l hRange, ?_, ?_⟩
  · apply (cancel_mono (componentSubcomplex E P).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, l.fac_left]
  · rw [← Category.assoc, Subcomplex.lift_ι, l.fac_right]

/-- If `q : E ⟶ B` is a trivial Kan fibration and `PE` is the pullback of `PB` along `q`
(`PE e ↔ PB (q e)`), then `componentSubcomplexMap q : componentSubcomplex E PE ⟶ componentSubcomplex B PB`
is a trivial Kan fibration! -/
private theorem trivialKanFibrations_componentSubcomplexMap {E B : SSet.{v}} {q : E ⟶ B}
    (hq : trivialKanFibrations q) {PE : E _⦋0⦌ → Prop} {PB : B _⦋0⦌ → Prop}
    (hEquiv : ∀ e : E _⦋0⦌, PE e ↔ PB (q.app (op ⦋0⦌) e)) :
    trivialKanFibrations (componentSubcomplexMap q (fun e he ↦ (hEquiv e).1 he)) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hq ⊢
  intro K L i hi
  refine ⟨fun {f b} sq ↦ ?_⟩
  have hSqE : CommSq (f ≫ (componentSubcomplex E PE).ι) i q (b ≫ (componentSubcomplex B PB).ι) :=
    ⟨by rw [Category.assoc, ← componentSubcomplexMap_ι q (fun e he ↦ (hEquiv e).1 he),
      ← Category.assoc, sq.w, Category.assoc]⟩
  obtain ⟨l⟩ := ((hq i hi).sq_hasLift hSqE).exists_lift
  have hRange : Subcomplex.range l.l ≤ componentSubcomplex E PE := by
    rw [range_le_componentSubcomplex_iff]
    intro t
    rw [hEquiv]
    have hEq := ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_right (op ⦋0⦌)) t
    change q.app (op ⦋0⦌) (l.l.app (op ⦋0⦌) t) =
      (componentSubcomplex B PB).ι.app (op ⦋0⦌) (b.app (op ⦋0⦌) t) at hEq
    rw [hEq]
    have hv0 := (mem_componentSubcomplex_iff.1 (b.app (op ⦋0⦌) t).2) 0
    have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by decide
    rw [hid, op_id, B.map_id] at hv0; exact hv0
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift l.l hRange, ?_, ?_⟩
  · apply (cancel_mono (componentSubcomplex E PE).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, l.fac_left]
  · apply (cancel_mono (componentSubcomplex B PB).ι).1
    rw [Category.assoc, componentSubcomplexMap_ι, Subcomplex.lift_ι_assoc, l.fac_right]

/-- Strict vertex fiber of `componentSubcomplex E P` over `b : B _⦋0⦌` is canonically isomorphic
to `componentSubcomplex (pullback q (const b)) (P ∘ fst)`. -/
private def componentSubcomplexFiberIso {E B : SSet.{v}} (q : E ⟶ B) (P : E _⦋0⦌ → Prop)
    (b : B _⦋0⦌) :
    pullback ((componentSubcomplex E P).ι ≫ q) (SSet.const b : (Δ[0] : SSet.{v}) ⟶ B) ≅
      (componentSubcomplex (pullback q (SSet.const b : (Δ[0] : SSet.{v}) ⟶ B))
        (fun x ↦ P ((pullback.fst q (SSet.const b)).app (op ⦋0⦌) x)) : SSet.{v}) := by
  let Pb := pullback q (SSet.const b : (Δ[0] : SSet.{v}) ⟶ B)
  let P' : Pb _⦋0⦌ → Prop := fun x ↦ P ((pullback.fst q (SSet.const b)).app (op ⦋0⦌) x)
  have hPb : IsPullback
      (componentSubcomplexMap (pullback.fst q (SSet.const b)) (fun _ hx ↦ hx))
      ((componentSubcomplex Pb P').ι ≫ pullback.snd q (SSet.const b))
      ((componentSubcomplex E P).ι ≫ q) (SSet.const b) := by
    refine ⟨⟨by
      rw [← Category.assoc, componentSubcomplexMap_ι, Category.assoc, pullback.condition,
        Category.assoc]⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun s ↦ Subcomplex.lift
        (pullback.lift (s.fst ≫ (componentSubcomplex E P).ι) s.snd (by
          rw [Category.assoc]; exact s.condition))
        (by
          rw [range_le_componentSubcomplex_iff]
          intro t
          dsimp only [P']
          have h1 := ConcreteCategory.congr_hom
            (NatTrans.congr_app (pullback.lift_fst (f := q) (g := SSet.const b)
              (s.fst ≫ (componentSubcomplex E P).ι) s.snd (by rw [Category.assoc]; exact s.condition)) (op ⦋0⦌)) t
          change (pullback.fst q (SSet.const b)).app (op ⦋0⦌)
            ((pullback.lift (s.fst ≫ (componentSubcomplex E P).ι) s.snd
              (by rw [Category.assoc]; exact s.condition)).app (op ⦋0⦌) t) =
            (componentSubcomplex E P).ι.app (op ⦋0⦌) (s.fst.app (op ⦋0⦌) t) at h1
          rw [h1]
          have hv0 := (mem_componentSubcomplex_iff.1 (s.fst.app (op ⦋0⦌) t).2) 0
          have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by decide
          rw [hid, op_id, E.map_id] at hv0; exact hv0))
        (fun s ↦ by
          apply (cancel_mono (componentSubcomplex E P).ι).1
          rw [Category.assoc, componentSubcomplexMap_ι, Subcomplex.lift_ι_assoc, pullback.lift_fst])
        (fun s ↦ by
          rw [← Category.assoc, Subcomplex.lift_ι, pullback.lift_snd])
        (fun s m hm1 hm2 ↦ by
          apply (cancel_mono (componentSubcomplex Pb P').ι).1
          rw [Subcomplex.lift_ι]
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst,
              ← componentSubcomplexMap_ι (pullback.fst q (SSet.const b)) (fun _ hx ↦ hx),
              ← Category.assoc, hm1]
          · rw [Category.assoc, pullback.lift_snd, hm2])⟩⟩
  exact hPb.isoPullback.symm

/-- Any edge `e` in `simplicialOvercategory (const (op A))` over an edge `op Z₁ → op Z₂` in
`ambientOppositeCatInfinity` whose underlying functor is `f : Z₂ ⟶ Z₁` witnesses
`AreHomotopic (fiberVertexFunctor A Z₁ w₁) (fiberVertexFunctor A Z₂ w₂ ≫ f)`. -/
private theorem areHomotopic_of_overcategory_edge {A Z₁ Z₂ : SmallQuasicategory.{u + 1}}
    (e : (Δ[1] : SSet.{u + 2}) ⟶
      simplicialOvercategory (SSet.const (coherentNerveVertex
        (show ambientOppositeQuasicategories.{u + 1} from op A)) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
    (hSrc : (e ≫ simplicialOvercategoryProjection _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op Z₁))
    (hTgt : (e ≫ simplicialOvercategoryProjection _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op Z₂))
    (f : Z₂.1 ⟶ Z₁.1)
    (hf : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
      SSet.opFunctor.map ((e ≫ simplicialOvercategoryProjection _) ≫ catInfinity.oppositeIso.{u + 1}.inv) ≫
      (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom = catInfinityEdgeOf f) :
    let w₁ : (HigherToposTheory.rightMappingSpace
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op Z₁))
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A))) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (stdSimplex.δ (1 : Fin 2) ≫ e) (𝟙 _) (by
        rw [Category.assoc, Category.id_comp]; apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        have hδ1 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) =
            SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective; rfl
        rw [hδ1, SSet.const_comp, SSet.yonedaEquiv_const]; exact hSrc))
    let w₂ : (HigherToposTheory.rightMappingSpace
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op Z₂))
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A))) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (stdSimplex.δ (0 : Fin 2) ≫ e) (𝟙 _) (by
        rw [Category.assoc, Category.id_comp]; apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        have hδ0 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) =
            SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply stdSimplex.obj₀Equiv.injective; rfl
        rw [hδ0, SSet.const_comp, SSet.yonedaEquiv_const]; exact hTgt))
    AreHomotopic (fiberVertexFunctor A Z₁ w₁) (fiberVertexFunctor A Z₂ w₂ ≫ f) := by
  intro w₁ w₂
  have := Z₁.2
  let σ : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
      (simplicialOvercategoryHomEquiv _ Δ[1] e).val
  have hσ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = e ≫ simplicialOvercategoryProjection _ := by
    dsimp only [σ]; rw [← Category.assoc]
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u + 2} 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by decide)
    rw [h2]
    exact (simplicialOvercategoryProjection_homEquiv _ e).symm
  have hσ₁ : stdSimplex.δ (1 : Fin 3) ≫ σ =
      (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
        (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w₁)).val := by
    dsimp only [σ]; rw [← Category.assoc]
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
    have hId0 : stdSimplex.{u + 2}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 2}) := stdSimplex.{u + 2}.map_id ⦋0⦌
    rw [hId0, show AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌) =
      SimplexCategory.δ (1 : Fin 3) by decide] at hNat
    have h1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso.{u + 2} 1 0).inv =
        (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
    rw [h1, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality]
    congr 1
    dsimp only [w₁]
    rw [Equiv.symm_apply_apply]
    change (simplicialOvercategoryHomEquiv _ Δ[0] (stdSimplex.δ (1 : Fin 2) ≫ e)).val =
      (simplicialOvercategoryHomEquiv _ Δ[0] (pullback.lift (stdSimplex.δ (1 : Fin 2) ≫ e) (𝟙 _) _ ≫
        pullback.fst _ _)).val
    rw [pullback.lift_fst]
  have hσ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ =
      (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
        (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w₂)).val := by
    dsimp only [σ]; rw [← Category.assoc]
    have hNat := simplicialJoinStdIso_naturality.{u + 2} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    have hId0 : stdSimplex.{u + 2}.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 2}) := stdSimplex.{u + 2}.map_id ⦋0⦌
    rw [hId0, show AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) =
      SimplexCategory.δ (0 : Fin 3) by decide] at hNat
    have h0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u + 2} 1 0).inv =
        (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      exact (Iso.eq_inv_comp (simplicialJoinStdIso 0 0)).2 hNat.symm
    rw [h0, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality]
    congr 1
    dsimp only [w₂]
    rw [Equiv.symm_apply_apply]
    change (simplicialOvercategoryHomEquiv _ Δ[0] (stdSimplex.δ (0 : Fin 2) ≫ e)).val =
      (simplicialOvercategoryHomEquiv _ Δ[0] (pullback.lift (stdSimplex.δ (0 : Fin 2) ≫ e) (𝟙 _) _ ≫
        pullback.fst _ _)).val
    rw [pullback.lift_fst]
  let σCat : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
    (stdSimplex.opIso.{u + 2} ⦋2⦌).inv ≫
      SSet.opFunctor.map (σ ≫ catInfinity.oppositeIso.{u + 1}.inv) ≫
      (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom
  have hOpDelta (k : Fin 3) :
      stdSimplex.δ k ≫ (stdSimplex.opIso.{u + 2} ⦋2⦌).inv =
        (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ k.rev) := by
    apply SSet.yonedaEquiv.injective
    apply opObjEquiv.injective
    apply stdSimplex.ext; intro i
    fin_cases k <;> fin_cases i <;> rfl
  refine areHomotopic_catInfinity_twoSimplex σCat ?_ ?_ ?_
  · dsimp only [σCat]
    have hd2 := hOpDelta 2
    rw [show (2 : Fin 3).rev = 0 by decide] at hd2
    rw [← Category.assoc, hd2, Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
      ← SSet.opFunctor.map_comp, ← Category.assoc (stdSimplex.δ (0 : Fin 3)), hσ₀]
    exact opIso_edge_eq_catInfinityEdgeOf w₂
  · dsimp only [σCat]
    have hd0 := hOpDelta 0
    rw [show (0 : Fin 3).rev = 2 by decide] at hd0
    rw [← Category.assoc, hd0, Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
      ← SSet.opFunctor.map_comp, ← Category.assoc (stdSimplex.δ (2 : Fin 3)), hσ₂]
    exact hf
  · dsimp only [σCat]
    have hd1 := hOpDelta 1
    rw [show (1 : Fin 3).rev = 1 by decide] at hd1
    rw [← Category.assoc, hd1, Category.assoc, ← Category.assoc (SSet.opFunctor.map _),
      ← SSet.opFunctor.map_comp, ← Category.assoc (stdSimplex.δ (1 : Fin 3)), hσ₁]
    exact opIso_edge_eq_catInfinityEdgeOf w₁

/-- For any vertex `x : C _⦋0⦌`, the opposite of `C_{x/}` is canonically isomorphic to
`(C.op)_{/x.op}` compatibly with projections to `C.op`. -/
private def pointUndercategoryOpIso {C : SSet.{v}} (x : C _⦋0⦌) :
    (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).op ≅
      simplicialOvercategory (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{v}) ⟶ C.op) := by
  let p : (Δ[0] : SSet.{v}) ⟶ C := SSet.const x
  let pOp : (Δ[0] : SSet.{v}) ⟶ C.op := SSet.const (opObjEquiv.symm x)
  have h1 : (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ SSet.opFunctor.map p = pOp := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply opObjEquiv.injective; rw [Equiv.apply_symm_apply]
    dsimp only [p]; exact SSet.yonedaEquiv_const x
  have h2 : (stdSimplex.opIso.{v} ⦋0⦌).hom ≫ pOp = SSet.opFunctor.map p := by
    rw [← h1, Iso.hom_inv_id_assoc]
  let eCh : simplicialOvercategory (SSet.opFunctor.map p) ≅ simplicialOvercategory pOp :=
    { hom := simplicialOvercategoryRestrict (stdSimplex.opIso.{v} ⦋0⦌).inv h1
      inv := simplicialOvercategoryRestrict (stdSimplex.opIso.{v} ⦋0⦌).hom h2
      hom_inv_id := by
        apply (simplicialOvercategoryHomEquiv _ _).injective; apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_restrict,
          ← Category.id_comp (simplicialOvercategoryRestrict (stdSimplex.opIso.{v} ⦋0⦌).inv h1),
          simplicialOvercategoryHomEquiv_restrict, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
        have hId : (𝟙 (simplicialOvercategory (SSet.opFunctor.map p)) ×ₘ (stdSimplex.opIso.{v} ⦋0⦌).hom) ≫
            (𝟙 (simplicialOvercategory (SSet.opFunctor.map p)) ×ₘ (stdSimplex.opIso.{v} ⦋0⦌).inv) =
            𝟙 (simplicialOvercategory (SSet.opFunctor.map p), (Δ[0] : SSet.{v}).op) := by
          apply Prod.ext
          · exact Category.id_comp _
          · exact Iso.hom_inv_id _
        rw [hId, CategoryTheory.Functor.map_id, Category.id_comp]
      inv_hom_id := by
        apply (simplicialOvercategoryHomEquiv _ _).injective; apply Subtype.ext
        rw [simplicialOvercategoryHomEquiv_restrict,
          ← Category.id_comp (simplicialOvercategoryRestrict (stdSimplex.opIso.{v} ⦋0⦌).hom h2),
          simplicialOvercategoryHomEquiv_restrict, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
        have hId : (𝟙 (simplicialOvercategory pOp) ×ₘ (stdSimplex.opIso.{v} ⦋0⦌).inv) ≫
            (𝟙 (simplicialOvercategory pOp) ×ₘ (stdSimplex.opIso.{v} ⦋0⦌).hom) =
            𝟙 (simplicialOvercategory pOp, (Δ[0] : SSet.{v})) := by
          apply Prod.ext
          · exact Category.id_comp _
          · exact Iso.inv_hom_id _
        rw [hId, CategoryTheory.Functor.map_id, Category.id_comp] }
  exact simplicialUndercategoryOpIso p ≪≫ eCh

private theorem pointUndercategoryOpIso_hom_projection {C : SSet.{v}} (x : C _⦋0⦌) :
    (pointUndercategoryOpIso x).hom ≫
      simplicialOvercategoryProjection (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{v}) ⟶ C.op) =
      SSet.opFunctor.map (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) := by
  dsimp only [pointUndercategoryOpIso, Iso.trans_hom]
  rw [Category.assoc, simplicialOvercategoryRestrict_projection]
  dsimp only [simplicialUndercategoryOpIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Category.assoc, Category.assoc]
  have h1 : (simplicialOvercategoryIsoShared (SSet.opFunctor.map (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C))).inv ≫
      simplicialOvercategoryProjection _ = leftJoinExtensionsProjection _ := by
    rw [Iso.inv_comp_eq]; exact (simplicialOvercategoryIsoShared_projection _).symm
  rw [h1, joinExtensionsOpIso_projection, ← SSet.opFunctor.map_comp]
  exact congrArg SSet.opFunctor.map (simplicialUndercategoryIsoShared_projection _)

private theorem pointUndercategoryOpIso_vertex {C : SSet.{v}} (x : C _⦋0⦌)
    (c : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌) :
    (simplicialOvercategoryVertexEquiv (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{v}) ⟶ C.op)
      ((pointUndercategoryOpIso x).hom.app (op ⦋0⦌) (opObjEquiv.symm c))).val =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ (stdSimplex.opIso.{v} ⦋0⦌).inv) ≫
        oppositeCoconeDiagram (simplicialUndercategoryVertexEquiv (SSet.const x) c).val := by
  dsimp only [pointUndercategoryOpIso, Iso.trans_hom]
  rw [simplicialOvercategoryVertexEquiv_apply_val]
  have h1 : (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) =
      SSet.const (opObjEquiv.symm x) := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply opObjEquiv.injective; rw [Equiv.apply_symm_apply]; exact SSet.yonedaEquiv_const x
  have hApp : SSet.yonedaEquiv.symm
      (((simplicialUndercategoryOpIso (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).hom ≫
        simplicialOvercategoryRestrict (stdSimplex.opIso.{v} ⦋0⦌).inv h1).app
        (op ⦋0⦌) (opObjEquiv.symm c)) =
      SSet.yonedaEquiv.symm ((simplicialUndercategoryOpIso (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).hom.app
        (op ⦋0⦌) (opObjEquiv.symm c)) ≫
        simplicialOvercategoryRestrict (stdSimplex.opIso.{v} ⦋0⦌).inv h1 :=
    (SSet.yonedaEquiv_symm_comp ((simplicialUndercategoryOpIso (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).hom.app
      (op ⦋0⦌) (opObjEquiv.symm c)) (simplicialOvercategoryRestrict (stdSimplex.opIso.{v} ⦋0⦌).inv h1)).symm
  rw [hApp, simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
    simplicialUndercategoryOpIso_coneDiagram]

/-- For an ∞-topos `X`, the opposite of the coherent étale slice functor viewed in
`ambientOppositeCatInfinity.{u + 1}` over `op X`:
`χ_op : sliceBase X ⟶ (ambientOppositeCatInfinity)_{/op X}`. -/
private def sliceOverXOp {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    sliceBase X ⟶ simplicialOvercategory
      (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from
        op ⟨X, hX.quasicategory_ambient⟩)) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
  let vX := lTopVertex (LTopStrict.of hX)
  let vXCat := LTop.{u}.ι.app (op ⦋0⦌) vX
  have hvX : (catInfinity.oppositeIso.{u + 1}.hom).app (op ⦋0⦌) (opObjEquiv.symm vXCat) =
      coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from
        op ⟨X, hX.quasicategory_ambient⟩) := by
    apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
    rw [Equiv.apply_symm_apply, catInfinity.oppositeIso_vertex]
    exact congrArg Opposite.op (vertexEquiv_lTopVertex (LTopStrict.of hX))
  (SSet.opFunctorCompOpFunctorIso.app (sliceBase X)).inv ≫
    SSet.opFunctor.map (etaleSliceLTopEmbedding hX ≫
      simplicialUndercategoryPostcomp (SSet.const vX) LTop.{u}.ι ≫
      eqToHom (congrArg simplicialUndercategory (SSet.const_comp vX LTop.{u}.ι))) ≫
    (pointUndercategoryOpIso vXCat).hom ≫
    simplicialOvercategoryPostcomp (SSet.const (opObjEquiv.symm vXCat)) catInfinity.oppositeIso.{u + 1}.hom ≫
    eqToHom (congrArg simplicialOvercategory (by rw [SSet.const_comp, hvX]))

/-- Projection of `sliceOverXOp hX` to `ambientOppositeCatInfinity` is literally the opposite of
`sliceClassifier hX ≫ lTopEt.ι ≫ LTop.ι`. -/
private theorem sliceOverXOp_projection {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    sliceOverXOp hX ≫ simplicialOvercategoryProjection _ =
      (SSet.opFunctorCompOpFunctorIso.app (sliceBase X)).inv ≫
        SSet.opFunctor.map (sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι) ≫
        catInfinity.oppositeIso.{u + 1}.hom := by
  dsimp only [sliceOverXOp]
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  have hEqProj : ∀ {a b : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}} (h : a = b),
      eqToHom (congrArg simplicialOvercategory h) ≫ simplicialOvercategoryProjection b =
        simplicialOvercategoryProjection a := by
    rintro a _ rfl; simp
  rw [hEqProj _, simplicialOvercategoryPostcomp_projection, ← Category.assoc (pointUndercategoryOpIso _).hom,
    pointUndercategoryOpIso_hom_projection, ← Category.assoc (SSet.opFunctor.map _),
    ← SSet.opFunctor.map_comp]
  have hEqU : ∀ {a b : (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}} (h : a = b),
      eqToHom (congrArg simplicialUndercategory h) ≫ simplicialUndercategoryProjection b =
        simplicialUndercategoryProjection a := by
    rintro a _ rfl; simp
  rw [Category.assoc, Category.assoc, hEqU (SSet.const_comp _ _),
    show simplicialUndercategoryPostcomp (SSet.const (lTopVertex (LTopStrict.of hX))) LTop.{u}.ι ≫
      simplicialUndercategoryProjection _ = simplicialUndercategoryProjection _ ≫ LTop.{u}.ι from
      simplicialUndercategoryChange_projection _ _ _ _]
  have hEmb : etaleSliceLTopEmbedding hX ≫ simplicialUndercategoryProjection _ =
      sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι := by
    dsimp only [etaleSliceLTopEmbedding, etaleUndercategoryInclusion]
    rw [Category.assoc, Category.assoc,
      show ∀ {a b : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})} (h : a = b),
        eqToHom (congrArg simplicialUndercategory h) ≫ simplicialUndercategoryProjection b =
          simplicialUndercategoryProjection a from fun {a _} h ↦ by subst h; simp,
      show simplicialUndercategoryPostcomp (SSet.const (etaleVertex hX)) EtaleSliceFunctor.lTopEt.{u}.ι ≫
        simplicialUndercategoryProjection _ = simplicialUndercategoryProjection _ ≫ EtaleSliceFunctor.lTopEt.{u}.ι from
        simplicialUndercategoryChange_projection _ _ _ _,
      ← Category.assoc, etaleSliceFunctor_comp_projection]
    exact SSet.const_comp (etaleVertex hX) EtaleSliceFunctor.lTopEt.{u}.ι
  rw [← Category.assoc (etaleSliceLTopEmbedding hX), hEmb, Category.assoc]
  rw [SSet.const_comp]
  congr 1
  apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
  rw [Equiv.apply_symm_apply, catInfinity.oppositeIso_vertex]
  exact congrArg Opposite.op (vertexEquiv_lTopVertex (LTopStrict.of hX))

/-- Helper: injectivity of passing an edge `Δ[1] ⟶ ambientOppositeCatInfinity` to
`largeCatInfinity.{u}` via `catInfinity.oppositeIso.inv` and `opFunctor`. -/
private theorem ambientOppositeEdge_injective {e₁ e₂ : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}}
    (h : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
        SSet.opFunctor.map (e₁ ≫ catInfinity.oppositeIso.{u + 1}.inv) ≫
        (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom =
      (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
        SSet.opFunctor.map (e₂ ≫ catInfinity.oppositeIso.{u + 1}.inv) ≫
        (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom) :
    e₁ = e₂ := by
  have h1 := (cancel_epi (stdSimplex.opIso.{u + 2} ⦋1⦌).inv).1 h
  have h2 := (cancel_mono (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom).1 h1
  have h3 : e₁ ≫ catInfinity.oppositeIso.{u + 1}.inv = e₂ ≫ catInfinity.oppositeIso.{u + 1}.inv := by
    have hF := congrArg SSet.opFunctor.map h2
    have hNat₁ := SSet.opFunctorCompOpFunctorIso.hom.naturality (e₁ ≫ catInfinity.oppositeIso.{u + 1}.inv)
    have hNat₂ := SSet.opFunctorCompOpFunctorIso.hom.naturality (e₂ ≫ catInfinity.oppositeIso.{u + 1}.inv)
    change (SSet.opFunctor ⋙ SSet.opFunctor).map (e₁ ≫ catInfinity.oppositeIso.{u + 1}.inv) ≫
        (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}.op).hom =
      (SSet.opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u + 2})).hom ≫
        (e₁ ≫ catInfinity.oppositeIso.{u + 1}.inv) at hNat₁
    change (SSet.opFunctor ⋙ SSet.opFunctor).map (e₂ ≫ catInfinity.oppositeIso.{u + 1}.inv) ≫
        (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}.op).hom =
      (SSet.opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u + 2})).hom ≫
        (e₂ ≫ catInfinity.oppositeIso.{u + 1}.inv) at hNat₂
    have hEq : (SSet.opFunctor ⋙ SSet.opFunctor).map (e₁ ≫ catInfinity.oppositeIso.{u + 1}.inv) ≫
        (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}.op).hom =
      (SSet.opFunctor ⋙ SSet.opFunctor).map (e₂ ≫ catInfinity.oppositeIso.{u + 1}.inv) ≫
        (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}.op).hom :=
      congrArg (· ≫ (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}.op).hom) hF
    rw [hNat₁, hNat₂] at hEq
    exact (cancel_epi (SSet.opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{u + 2})).hom).1 hEq
  exact (cancel_mono catInfinity.oppositeIso.{u + 1}.inv).1 h3

/-- Opposite-join compatibility on `Δ[0] ★ Δ[0] ≅ Δ[1]`. -/
private theorem joinStdZeroOp_eq :
    (stdSimplex.opIso.{v} ⦋1⦌).inv ≫
      SSet.opFunctor.map ((simplicialJoinStdIso.{v} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ (stdSimplex.opIso.{v} ⦋0⦌).inv) ≫
        (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{v}) ⦋0⦌).inv) =
      (simplicialJoinStdIso.{v} 0 0).inv ≫
        (SSet.opFunctorCompOpFunctorIso.app (simplicialJoin (Δ[0] : SSet.{v}) Δ[0])).inv := by
  have h1 : (simplicialJoinStdIso.{v} 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ (stdSimplex.opIso.{v} ⦋0⦌).inv) ≫
      (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{v}) ⦋0⦌).inv =
      (stdSimplex.opIso.{v} ⦋1⦌).inv ≫ SSet.opFunctor.map (simplicialJoinStdIso.{v} 0 0).inv := by
    apply (cancel_mono (SSet.opFunctor.map (simplicialJoinStdIso.{v} 0 0).hom)).1
    apply (cancel_mono (stdSimplex.opIso.{v} ⦋1⦌).hom).1
    have hR : (((stdSimplex.opIso.{v} ⦋1⦌).inv ≫ SSet.opFunctor.map (simplicialJoinStdIso.{v} 0 0).inv) ≫
        SSet.opFunctor.map (simplicialJoinStdIso.{v} 0 0).hom) ≫ (stdSimplex.opIso.{v} ⦋1⦌).hom =
        𝟙 (Δ[1] : SSet.{v}) := by
      rw [Category.assoc ((stdSimplex.opIso.{v} ⦋1⦌).inv), ← SSet.opFunctor.map_comp,
        Iso.inv_hom_id, SSet.opFunctor.map_id, Category.comp_id, Iso.inv_hom_id]
    rw [hR]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext; intro i
    have hEval (k : Fin 2) (g : (Δ[1] : SSet.{v}) ⟶ Δ[1]) :
        (SSet.yonedaEquiv g) k =
          stdSimplex.obj₀Equiv (SSet.yonedaEquiv
            ((match k with
              | ⟨0, _⟩ => stdSimplex.δ (1 : Fin 2)
              | ⟨1, _⟩ => stdSimplex.δ (0 : Fin 2)) ≫ g)) := by
      fin_cases k
      · dsimp only
        rw [← delta_yonedaEquiv_local]; rfl
      · dsimp only
        rw [← delta_yonedaEquiv_local]; rfl
    refine (hEval i _).trans (Eq.trans ?_ (hEval i _).symm)
    congr 1; apply congrArg SSet.yonedaEquiv
    fin_cases i
    · dsimp only
      have hInl : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]; exact congrArg stdSimplex.map (by decide)
      have hVar : simplicialJoinInl (Δ[0] : SSet.{v}) (Δ[0] : SSet.{v}).op ≫
          (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{v}) ⦋0⦌).inv =
          (stdSimplex.opIso.{v} ⦋0⦌).inv ≫ SSet.opFunctor.map (simplicialJoinInr Δ[0] Δ[0]) := by
        rw [Iso.comp_inv_eq]
        exact ((Iso.inv_hom_id_assoc (stdSimplex.opIso.{v} ⦋0⦌) _).symm.trans
          (congrArg ((stdSimplex.opIso.{v} ⦋0⦌).inv ≫ ·)
            (oppositeUnderJoinSimplexIso_free (Δ[0] : SSet.{v}) ⦋0⦌).symm)).trans
          (Category.assoc _ _ _).symm
      have hLHS : stdSimplex.δ (1 : Fin 2) ≫
          (((simplicialJoinStdIso.{v} 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ (stdSimplex.opIso.{v} ⦋0⦌).inv) ≫
            (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{v}) ⦋0⦌).inv) ≫
            SSet.opFunctor.map (simplicialJoinStdIso.{v} 0 0).hom) ≫
            (stdSimplex.opIso.{v} ⦋1⦌).hom =
          (stdSimplex.opIso.{v} ⦋0⦌).inv ≫
            SSet.opFunctor.map (stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)) ≫
            (stdSimplex.opIso.{v} ⦋1⦌).hom := by
        calc _ = ((stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv) ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ (stdSimplex.opIso.{v} ⦋0⦌).inv)) ≫
                (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{v}) ⦋0⦌).inv ≫
                SSet.opFunctor.map (simplicialJoinStdIso.{v} 0 0).hom ≫
                (stdSimplex.opIso.{v} ⦋1⦌).hom := by simp only [Category.assoc]
          _ = (simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ (stdSimplex.opIso.{v} ⦋0⦌).inv)) ≫ _ :=
              congrArg (fun k ↦ (k ≫ _) ≫ _) hInl
          _ = simplicialJoinInl (Δ[0] : SSet.{v}) (Δ[0] : SSet.{v}).op ≫
                (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{v}) ⦋0⦌).inv ≫
                SSet.opFunctor.map (simplicialJoinStdIso.{v} 0 0).hom ≫
                (stdSimplex.opIso.{v} ⦋1⦌).hom := by
              rw [simplicialJoinInl_naturality, Category.id_comp]
          _ = ((simplicialJoinInl (Δ[0] : SSet.{v}) (Δ[0] : SSet.{v}).op ≫
                (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{v}) ⦋0⦌).inv) ≫
                SSet.opFunctor.map (simplicialJoinStdIso.{v} 0 0).hom) ≫
                (stdSimplex.opIso.{v} ⦋1⦌).hom := by simp only [Category.assoc]
          _ = (((stdSimplex.opIso.{v} ⦋0⦌).inv ≫
                SSet.opFunctor.map (simplicialJoinInr Δ[0] Δ[0])) ≫
                SSet.opFunctor.map (simplicialJoinStdIso.{v} 0 0).hom) ≫
                (stdSimplex.opIso.{v} ⦋1⦌).hom :=
              congrArg (fun k ↦ (k ≫ _) ≫ _) hVar
          _ = _ := by
              rw [Category.assoc (stdSimplex.opIso.{v} ⦋0⦌).inv, ← SSet.opFunctor.map_comp,
                simplicialJoinStdIso_inr, Category.assoc]
      rw [hLHS, Category.comp_id]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
    · dsimp only
      have hInr : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]; exact congrArg stdSimplex.map (by decide)
      have hFix : simplicialJoinInr (Δ[0] : SSet.{v}) (Δ[0] : SSet.{v}).op ≫
          (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{v}) ⦋0⦌).inv =
          SSet.opFunctor.map (simplicialJoinInl Δ[0] Δ[0]) := by
        rw [Iso.comp_inv_eq]
        exact (oppositeUnderJoinSimplexIso_fixed (Δ[0] : SSet.{v}) ⦋0⦌).symm
      have hLHS : stdSimplex.δ (0 : Fin 2) ≫
          (((simplicialJoinStdIso.{v} 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ (stdSimplex.opIso.{v} ⦋0⦌).inv) ≫
            (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{v}) ⦋0⦌).inv) ≫
            SSet.opFunctor.map (simplicialJoinStdIso.{v} 0 0).hom) ≫
            (stdSimplex.opIso.{v} ⦋1⦌).hom =
          (stdSimplex.opIso.{v} ⦋0⦌).inv ≫
            SSet.opFunctor.map (stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)) ≫
            (stdSimplex.opIso.{v} ⦋1⦌).hom := by
        calc _ = ((stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{v} 0 0).inv) ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ (stdSimplex.opIso.{v} ⦋0⦌).inv)) ≫
                (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{v}) ⦋0⦌).inv ≫
                SSet.opFunctor.map (simplicialJoinStdIso.{v} 0 0).hom ≫
                (stdSimplex.opIso.{v} ⦋1⦌).hom := by simp only [Category.assoc]
          _ = (simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ (stdSimplex.opIso.{v} ⦋0⦌).inv)) ≫ _ :=
              congrArg (fun k ↦ (k ≫ _) ≫ _) hInr
          _ = ((stdSimplex.opIso.{v} ⦋0⦌).inv ≫
                simplicialJoinInr (Δ[0] : SSet.{v}) (Δ[0] : SSet.{v}).op) ≫
                (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{v}) ⦋0⦌).inv ≫
                SSet.opFunctor.map (simplicialJoinStdIso.{v} 0 0).hom ≫
                (stdSimplex.opIso.{v} ⦋1⦌).hom := by
              rw [simplicialJoinInr_naturality]
          _ = (stdSimplex.opIso.{v} ⦋0⦌).inv ≫
                ((simplicialJoinInr (Δ[0] : SSet.{v}) (Δ[0] : SSet.{v}).op ≫
                (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{v}) ⦋0⦌).inv) ≫
                SSet.opFunctor.map (simplicialJoinStdIso.{v} 0 0).hom) ≫
                (stdSimplex.opIso.{v} ⦋1⦌).hom := by simp only [Category.assoc]
          _ = (stdSimplex.opIso.{v} ⦋0⦌).inv ≫
                (SSet.opFunctor.map (simplicialJoinInl Δ[0] Δ[0]) ≫
                SSet.opFunctor.map (simplicialJoinStdIso.{v} 0 0).hom) ≫
                (stdSimplex.opIso.{v} ⦋1⦌).hom :=
              congrArg (fun k ↦ _ ≫ (k ≫ _) ≫ _) hFix
          _ = _ := by
              rw [← SSet.opFunctor.map_comp, simplicialJoinStdIso_inl]
      rw [hLHS, Category.comp_id]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
  rw [h1, SSet.opFunctor.map_comp, ← Category.assoc,
    show (stdSimplex.opIso.{v} ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.opIso.{v} ⦋1⦌).inv =
      (SSet.opFunctorCompOpFunctorIso.app (Δ[1] : SSet.{v})).inv from by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl]
  exact (SSet.opFunctorCompOpFunctorIso.inv.naturality (simplicialJoinStdIso.{v} 0 0).inv).symm

/-- Vertex & edge characterization of `sliceOverXOp hX`: at every vertex `ULift.up V` of
`sliceBase X`, `sliceOverXOp hX` lands over `op C_V` with edge literally `edgePosetDiagram p_V`. -/
private theorem sliceOverXOp_vertex_edge {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (V : X _⦋0⦌) :
    let X_qc : SmallQuasicategory.{u + 1} := ⟨X, hX.quasicategory_ambient⟩
    let C_V := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
      (op ⦋0⦌) (sliceBaseOpVertex V))
    let vV := (etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex V)
    let eL_V := (undercategoryVertexEdge (etaleVertex hX) vV).map EtaleSliceFunctor.lTopEt.{u}.ι
    have hDomV : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eL_V.edge.1)).1 = X := by
      have h1 : (largeCatInfinity.{u}).δ (1 : Fin 2) eL_V.edge.1 = (lTopVertex (LTopStrict.of hX)).1 :=
        congrArg Subtype.val eL_V.src_eq
      exact congrArg Subtype.val ((congrArg catInfinity.vertexEquiv h1).trans
        (vertexEquiv_lTopVertex (LTopStrict.of hX)))
    have hCodV : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eL_V.edge.1)).1 = C_V.1 := by
      have hpV : (simplicialUndercategoryProjection _).app (op ⦋0⦌) vV =
          (sliceClassifier hX).app (op ⦋0⦌) (sliceBaseOpVertex V) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (etaleSliceFunctor_comp_projection hX) (op ⦋0⦌)) _
      have h1 : (largeCatInfinity.{u}).δ (0 : Fin 2) eL_V.edge.1 =
          ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app (op ⦋0⦌) (sliceBaseOpVertex V)) :=
        congrArg (fun z ↦ z.1.1) ((undercategoryVertexEdge (etaleVertex hX) vV).tgt_eq.trans hpV)
      exact congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h1
    let p_V : X ⟶ C_V.1 := eqToHom hDomV.symm ≫ lTopEdgeInverseImage eL_V ≫ eqToHom hCodV
    (sliceOverXOp hX ≫ simplicialOvercategoryProjection _).app (op ⦋0⦌) (ULift.up V) =
      coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V) ∧
    overcategoryVertexEdgeMap ((sliceOverXOp hX).app (op ⦋0⦌) (ULift.up V)) =
      edgePosetDiagram (A := X_qc) (B := C_V) p_V ∧
    IsInverseImageFunctor p_V := by
  dsimp only
  let X_qc : SmallQuasicategory.{u + 1} := ⟨X, hX.quasicategory_ambient⟩
  let C_V := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
    (op ⦋0⦌) (sliceBaseOpVertex V))
  let vV := (etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex V)
  let eL_V := (undercategoryVertexEdge (etaleVertex hX) vV).map EtaleSliceFunctor.lTopEt.{u}.ι
  have hDomV : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eL_V.edge.1)).1 = X := by
    have h1 : (largeCatInfinity.{u}).δ (1 : Fin 2) eL_V.edge.1 = (lTopVertex (LTopStrict.of hX)).1 :=
      congrArg Subtype.val eL_V.src_eq
    exact congrArg Subtype.val ((congrArg catInfinity.vertexEquiv h1).trans
      (vertexEquiv_lTopVertex (LTopStrict.of hX)))
  have hCodV : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eL_V.edge.1)).1 = C_V.1 := by
    have hpV : (simplicialUndercategoryProjection _).app (op ⦋0⦌) vV =
        (sliceClassifier hX).app (op ⦋0⦌) (sliceBaseOpVertex V) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (etaleSliceFunctor_comp_projection hX) (op ⦋0⦌)) _
    have h1 : (largeCatInfinity.{u}).δ (0 : Fin 2) eL_V.edge.1 =
        ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app (op ⦋0⦌) (sliceBaseOpVertex V)) :=
      congrArg (fun z ↦ z.1.1) ((undercategoryVertexEdge (etaleVertex hX) vV).tgt_eq.trans hpV)
    exact congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h1
  let p_V : X ⟶ C_V.1 := eqToHom hDomV.symm ≫ lTopEdgeInverseImage eL_V ≫ eqToHom hCodV
  refine ⟨?_, ?_, ?_⟩
  · have hProj := ConcreteCategory.congr_hom (NatTrans.congr_app (sliceOverXOp_projection hX) (op ⦋0⦌))
      (ULift.up.{u + 2, u + 1} V)
    refine hProj.trans ?_
    apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
    rw [Equiv.apply_symm_apply]
    exact catInfinity.oppositeIso_vertex _
  · apply ambientOppositeEdge_injective
    rw [edgePosetDiagram_eq_opEdge (A := X_qc) (B := C_V) p_V]
    -- Show the left-hand side equals `SSet.yonedaEquiv.symm eL_V.edge.1`, and `catInfinityEdgeOf p_V` too!
    have hCatEdge : catInfinityEdgeOf (C := X_qc) (D := C_V) p_V = SSet.yonedaEquiv.symm eL_V.edge.1 := by
      -- Both are edges in `largeCatInfinity.{u}` with the same underlying functor `lTopEdgeInverseImage eL_V`
      have hSrcE : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eL_V.edge.1) = X_qc :=
        Subtype.ext hDomV
      have hTgtE : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eL_V.edge.1) = C_V :=
        Subtype.ext hCodV
      have key : ∀ {A' B' : SmallQuasicategory.{u + 1}} (hA : A' = X_qc) (hB : B' = C_V)
          (e : CoherentNerveEdge (C := catInfinitySimplicial.{u + 1}) A' B'),
          catInfinityEdgeOf (C := X_qc) (D := C_V)
            (eqToHom (congrArg Subtype.val hA.symm) ≫
              catInfinity.homVertexEquiv A' B' (coherentNerveEdgeEquiv _ _ e) ≫
              eqToHom (congrArg Subtype.val hB)) = e.val := by
        rintro _ _ rfl rfl e
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        exact congrArg Subtype.val ((catInfinity.edgeEquiv X_qc C_V).symm_apply_apply e)
      exact key hSrcE hTgtE ⟨SSet.yonedaEquiv.symm eL_V.edge.1,
        by rw [show stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = stdSimplex.δ 1 from rfl,
          ← delta_yonedaEquiv_local, Equiv.apply_symm_apply]; rfl,
        by rw [show stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = stdSimplex.δ 0 from rfl,
          ← delta_yonedaEquiv_local, Equiv.apply_symm_apply]; rfl⟩
    rw [hCatEdge]
    -- Compute the cone diagram of `(sliceOverXOp hX).app (op ⦋0⦌) (ULift.up V)` via `simplicialUndercategoryOpIso_coneDiagram`
    let vX := lTopVertex (LTopStrict.of hX)
    let vXCat := LTop.{u}.ι.app (op ⦋0⦌) vX
    let vV_cat : (simplicialUndercategory (SSet.const vXCat : (Δ[0] : SSet.{u + 2}) ⟶ largeCatInfinity.{u})) _⦋0⦌ :=
      ((etaleSliceLTopEmbedding hX ≫
        simplicialUndercategoryPostcomp (SSet.const vX) LTop.{u}.ι ≫
        eqToHom (congrArg simplicialUndercategory (SSet.const_comp vX LTop.{u}.ι))).app (op ⦋0⦌))
        (sliceBaseOpVertex V)
    have hvV_edge : (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
        (simplicialUndercategoryVertexEquiv (SSet.const vXCat) vV_cat).val =
        SSet.yonedaEquiv.symm eL_V.edge.1 := by
      have hPost : ∀ {A B : SSet.{u + 2}} (f : A ⟶ B) (x : A _⦋0⦌) (y : B _⦋0⦌) (hy : f.app (op ⦋0⦌) x = y)
          (c : (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u + 2}) ⟶ A)) _⦋0⦌),
          (simplicialUndercategoryVertexEquiv (SSet.const y)
            ((simplicialUndercategoryPostcomp (SSet.const x) f ≫
              eqToHom (congrArg simplicialUndercategory (by rw [SSet.const_comp, hy]))).app (op ⦋0⦌) c)).val =
            (simplicialUndercategoryVertexEquiv (SSet.const x) c).val ≫ f := by
        intro A B f x y hy c
        subst hy
        have hEq : ∀ {q : (Δ[0] : SSet.{u + 2}) ⟶ B} (hq : SSet.const x ≫ f = q),
            (simplicialUndercategoryVertexEquiv q
              ((simplicialUndercategoryPostcomp (SSet.const x) f ≫
                eqToHom (congrArg simplicialUndercategory hq)).app (op ⦋0⦌) c)).val =
              (simplicialUndercategoryVertexEquiv (SSet.const x) c).val ≫ f := by
          rintro _ rfl
          simp only [eqToHom_refl, Category.comp_id]
          rw [simplicialUndercategoryVertexEquiv_apply_val, simplicialUndercategoryVertexEquiv_apply_val,
            ← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryHomEquiv_postcomp]
        exact hEq (SSet.const_comp x f)
      dsimp only [vV_cat, etaleSliceLTopEmbedding, etaleUndercategoryInclusion]
      have h1 := hPost LTop.{u}.ι vX vXCat rfl
        ((simplicialUndercategoryPostcomp (SSet.const (etaleVertex hX)) EtaleSliceFunctor.lTopEt.{u}.ι ≫
          eqToHom (congrArg simplicialUndercategory (SSet.const_comp (etaleVertex hX) EtaleSliceFunctor.lTopEt.{u}.ι))).app
            (op ⦋0⦌) vV)
      have h2 := hPost EtaleSliceFunctor.lTopEt.{u}.ι (etaleVertex hX) vX rfl vV
      refine (congrArg ((simplicialJoinStdIso.{u + 2} 0 0).inv ≫ ·) (h1.trans (congrArg (· ≫ LTop.{u}.ι) h2))).trans ?_
      rw [← Category.assoc, ← Category.assoc]
      have hUE : (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          (simplicialUndercategoryVertexEquiv (SSet.const (etaleVertex hX)) vV).val =
          SSet.yonedaEquiv.symm (undercategoryVertexEdge (etaleVertex hX) vV).edge := by
        apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
      rw [hUE, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      rfl
    have hOV : overcategoryVertexEdgeMap ((sliceOverXOp hX).app (op ⦋0⦌) (ULift.up V)) =
        (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ (stdSimplex.opIso.{u + 2} ⦋0⦌).inv)) ≫
          oppositeCoconeDiagram (simplicialUndercategoryVertexEquiv (SSet.const vXCat) vV_cat).val ≫
          catInfinity.oppositeIso.{u + 1}.hom := by
      have hPostO : ∀ {A B : SSet.{u + 2}} (f : A ⟶ B) (x : A _⦋0⦌) (y : B _⦋0⦌)
          (hy : f.app (op ⦋0⦌) x = y)
          (c : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 2}) ⟶ A)) _⦋0⦌),
          (simplicialOvercategoryVertexEquiv (SSet.const y)
            ((simplicialOvercategoryPostcomp (SSet.const x) f ≫
              eqToHom (congrArg simplicialOvercategory (by rw [SSet.const_comp, hy]))).app (op ⦋0⦌) c)).val =
            (simplicialOvercategoryVertexEquiv (SSet.const x) c).val ≫ f := by
        intro A B f x y hy c
        subst hy
        have hEq : ∀ {q : (Δ[0] : SSet.{u + 2}) ⟶ B} (hq : SSet.const x ≫ f = q),
            (simplicialOvercategoryVertexEquiv q
              ((simplicialOvercategoryPostcomp (SSet.const x) f ≫
                eqToHom (congrArg simplicialOvercategory hq)).app (op ⦋0⦌) c)).val =
              (simplicialOvercategoryVertexEquiv (SSet.const x) c).val ≫ f := by
          rintro _ rfl
          simp only [eqToHom_refl, Category.comp_id]
          rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val,
            ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_postcomp]
        exact hEq (SSet.const_comp x f)
      have hvX' : (catInfinity.oppositeIso.{u + 1}.hom).app (op ⦋0⦌) (opObjEquiv.symm vXCat) =
          coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op X_qc) := by
        apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
        rw [Equiv.apply_symm_apply, catInfinity.oppositeIso_vertex]
        exact congrArg Opposite.op (vertexEquiv_lTopVertex (LTopStrict.of hX))
      dsimp only [overcategoryVertexEdgeMap]
      refine congrArg ((simplicialJoinStdIso.{u + 2} 0 0).inv ≫ ·) ?_
      have hAppEq : (sliceOverXOp hX).app (op ⦋0⦌) (ULift.up.{u + 2, u + 1} V) =
          (simplicialOvercategoryPostcomp (SSet.const (opObjEquiv.symm vXCat))
            catInfinity.oppositeIso.{u + 1}.hom ≫
            eqToHom (congrArg simplicialOvercategory (by rw [SSet.const_comp, hvX']))).app (op ⦋0⦌)
            ((pointUndercategoryOpIso vXCat).hom.app (op ⦋0⦌) (opObjEquiv.symm vV_cat)) := rfl
      rw [hAppEq]
      have hStep := hPostO catInfinity.oppositeIso.{u + 1}.hom (opObjEquiv.symm vXCat)
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op X_qc)) hvX'
        ((pointUndercategoryOpIso vXCat).hom.app (op ⦋0⦌) (opObjEquiv.symm vV_cat))
      exact (hStep.trans (congrArg (· ≫ catInfinity.oppositeIso.{u + 1}.hom)
        (pointUndercategoryOpIso_vertex vXCat vV_cat))).trans (Category.assoc _ _ _)
    rw [hOV, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    dsimp only [oppositeCoconeDiagram]
    rw [← Category.assoc ((simplicialJoinStdIso.{u + 2} 0 0).inv),
      ← Category.assoc ((simplicialJoinStdIso.{u + 2} 0 0).inv ≫ _),
      SSet.opFunctor.map_comp, ← Category.assoc (stdSimplex.opIso.{u + 2} ⦋1⦌).inv]
    have hJoinOp' : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
        SSet.opFunctor.map (((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ (stdSimplex.opIso.{u + 2} ⦋0⦌).inv)) ≫
          (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u + 2}) ⦋0⦌).inv) =
        (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          (SSet.opFunctorCompOpFunctorIso.app (simplicialJoin (Δ[0] : SSet.{u + 2}) Δ[0])).inv :=
      (congrArg (fun k ↦ (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ SSet.opFunctor.map k)
        (Category.assoc _ _ _)).trans joinStdZeroOp_eq.{u + 2}
    have hL : ((stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
        SSet.opFunctor.map (((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ (stdSimplex.opIso.{u + 2} ⦋0⦌).inv)) ≫
          (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u + 2}) ⦋0⦌).inv) ≫
        SSet.opFunctor.map (SSet.opFunctor.map
          (simplicialUndercategoryVertexEquiv (SSet.const vXCat) vV_cat).val)) ≫
        (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom =
        (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
        (SSet.opFunctorCompOpFunctorIso.app (simplicialJoin (Δ[0] : SSet.{u + 2}) Δ[0])).inv ≫
        (SSet.opFunctor ⋙ SSet.opFunctor).map
          (simplicialUndercategoryVertexEquiv (SSet.const vXCat) vV_cat).val ≫
        (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom := by
      calc _ = (((stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
              SSet.opFunctor.map (((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
                simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ (stdSimplex.opIso.{u + 2} ⦋0⦌).inv)) ≫
                (oppositeUnderJoinSimplexIso (Δ[0] : SSet.{u + 2}) ⦋0⦌).inv)) ≫
              SSet.opFunctor.map (SSet.opFunctor.map
                (simplicialUndercategoryVertexEquiv (SSet.const vXCat) vV_cat).val)) ≫
              (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom :=
            congrArg (· ≫ _) (Category.assoc _ _ _).symm
        _ = (((simplicialJoinStdIso.{u + 2} 0 0).inv ≫
              (SSet.opFunctorCompOpFunctorIso.app (simplicialJoin (Δ[0] : SSet.{u + 2}) Δ[0])).inv) ≫
              SSet.opFunctor.map (SSet.opFunctor.map
                (simplicialUndercategoryVertexEquiv (SSet.const vXCat) vV_cat).val)) ≫
              (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom :=
            congrArg (fun k ↦ (k ≫ _) ≫ _) hJoinOp'
        _ = _ := by
            rw [Category.assoc, Category.assoc]
            rfl
    refine hL.trans ?_
    have hNat := SSet.opFunctorCompOpFunctorIso.hom.naturality
      (simplicialUndercategoryVertexEquiv (SSet.const vXCat) vV_cat).val
    change (SSet.opFunctor ⋙ SSet.opFunctor).map _ ≫
        (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom =
      (SSet.opFunctorCompOpFunctorIso.app (simplicialJoin (Δ[0] : SSet.{u + 2}) Δ[0])).hom ≫
        (simplicialUndercategoryVertexEquiv (SSet.const vXCat) vV_cat).val at hNat
    rw [hNat, Iso.inv_hom_id_assoc]
    exact hvV_edge
  · have hEt : IsEtaleLeftGeometricMorphism.{u, u + 1} (lTopEdgeInverseImage eL_V) :=
      (EtaleSliceFunctor.edge_mem_lTopEt_iff eL_V).1 (undercategoryVertexEdge (etaleVertex hX) vV).edge.2
    obtain ⟨φ, hφ_eq, -⟩ := hEt
    have hInvRaw : IsInverseImageFunctor (lTopEdgeInverseImage eL_V) :=
      hφ_eq.symm ▸ IsInverseImageFunctor.of_geometricMorphism φ
    have key : ∀ {A B : SSet.{u + 1}} (hA : A = X) (hB : B = C_V.1) (f : A ⟶ B),
        IsInverseImageFunctor f → IsInverseImageFunctor (eqToHom hA.symm ≫ f ≫ eqToHom hB) := by
      rintro A B rfl rfl f hf; simpa using hf
    exact key hDomV hCodV (lTopEdgeInverseImage eL_V) hInvRaw

end PartAGlobal

end

end HigherToposTheory.EtaleSliceFullFaithfulness
