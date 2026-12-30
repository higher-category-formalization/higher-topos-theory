module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartA3
import HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter5.CompactlyGeneratedCategories
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import all HigherToposTheory.Chapter5.TwoVariableHomEdges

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

/-! ### Section 4c-5: Main Part A Reduction (`partA_reduction`) -/

section PartAReduction

/-- Generic composition law for `simplicialOvercategoryRestrict` (avoids transparency issues
when `C = ambientOppositeCatInfinity`). -/
private theorem simplicialOvercategoryRestrict_comp_local {A B D C : SSet.{v}}
    {p : D ⟶ C} {q : B ⟶ C} {r : A ⟶ C}
    (k₁ : B ⟶ D) (hk₁ : k₁ ≫ p = q)
    (k₂ : A ⟶ B) (hk₂ : k₂ ≫ q = r)
    (k₃ : A ⟶ D) (hk₃ : k₃ ≫ p = r) (heq : k₂ ≫ k₁ = k₃) :
    simplicialOvercategoryRestrict k₁ hk₁ ≫ simplicialOvercategoryRestrict k₂ hk₂ =
      simplicialOvercategoryRestrict k₃ hk₃ := by
  subst heq
  apply (simplicialOvercategoryHomEquiv r _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryRestrict k₁ hk₁), simplicialOvercategoryHomEquiv_restrict,
    ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← Category.id_comp (simplicialOvercategoryRestrict (k₂ ≫ k₁) hk₃), simplicialOvercategoryHomEquiv_restrict]
  congr 2

/-- Generic endpoint evaluation for the image of an `Edge` along a simplicial map `f : A ⟶ B`. -/
private theorem edge_map_src_tgt {A B : SSet.{v}} (f : A ⟶ B) {x y : A _⦋0⦌} (e : Edge x y) :
    (SSet.yonedaEquiv.symm e.edge ≫ f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = f.app (op ⦋0⦌) x ∧
    (SSet.yonedaEquiv.symm e.edge ≫ f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = f.app (op ⦋0⦌) y := by
  constructor
  · have hδ1 : (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply stdSimplex.obj₀Equiv.injective; rfl
    have h1 := congrArg (fun g ↦ SSet.yonedaEquiv (g ≫ SSet.yonedaEquiv.symm e.edge ≫ f)) hδ1
    rw [SSet.const_comp, SSet.yonedaEquiv_const] at h1
    refine h1.symm.trans ?_
    rw [← Category.assoc, SSet.yonedaEquiv_comp, ← delta_yonedaEquiv_local,
      Equiv.apply_symm_apply, e.src_eq]
  · have hδ0 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply stdSimplex.obj₀Equiv.injective; rfl
    have h1 := congrArg (fun g ↦ SSet.yonedaEquiv (g ≫ SSet.yonedaEquiv.symm e.edge ≫ f)) hδ0
    rw [SSet.const_comp, SSet.yonedaEquiv_const] at h1
    refine h1.symm.trans ?_
    rw [← Category.assoc, SSet.yonedaEquiv_comp, ← delta_yonedaEquiv_local,
      Equiv.apply_symm_apply, e.tgt_eq]

/-- Generic `δ 1` / `δ 0` evaluation of an edge `SSet.yonedaEquiv.symm e.edge ≫ f`. -/
private theorem delta_edge_map_src_tgt {A B : SSet.{v}} (f : A ⟶ B) {x y : A _⦋0⦌} (e : Edge x y) :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge ≫ f) = f.app (op ⦋0⦌) x ∧
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge ≫ f) = f.app (op ⦋0⦌) y := by
  constructor
  · rw [← Category.assoc, SSet.yonedaEquiv_comp, ← delta_yonedaEquiv_local,
      Equiv.apply_symm_apply, e.src_eq]
  · rw [← Category.assoc, SSet.yonedaEquiv_comp, ← delta_yonedaEquiv_local,
      Equiv.apply_symm_apply, e.tgt_eq]

/-- Helper: a trivial Kan fibration is surjective on 0-simplices. -/
private theorem exists_lift_vertex_of_trivialKanFibrations {E B : SSet.{v}} {p : E ⟶ B}
    (hp : trivialKanFibrations p) (b : B _⦋0⦌) :
    ∃ e : E _⦋0⦌, p.app (op ⦋0⦌) e = b := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hp
  let bot0 : Subcomplex (Δ[0] : SSet.{v}) := ⊥
  have hEmpty : ∀ d (x : (bot0 : SSet.{v}).obj d), False := fun _ x ↦ x.2
  let f0 : (bot0 : SSet.{v}) ⟶ E :=
    { app := fun d ↦ TypeCat.ofHom fun x ↦ (hEmpty d x).elim
      naturality := fun _ _ _ ↦ by ext x; exact (hEmpty _ x).elim }
  have sq : CommSq f0 bot0.ι p (SSet.const b) :=
    ⟨by apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; exact (hEmpty d x).elim⟩
  obtain ⟨l⟩ := ((hp bot0.ι inferInstance).sq_hasLift sq).exists_lift
  refine ⟨SSet.yonedaEquiv l.l, ?_⟩
  rw [← SSet.yonedaEquiv_comp, l.fac_right, SSet.yonedaEquiv_const]

/-- Helper: if a vertex `w` of `rightMappingSpace (op C) (op C)` has constant edge
`overcategoryVertexEdgeMap (fst w) = const (op C)`, then `fiberVertexFunctor C C w = 𝟙 C.1`. -/
private theorem fiberVertexFunctor_of_const_edge (C : SmallQuasicategory.{u + 1})
    (w : (HigherToposTheory.rightMappingSpace
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C))
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C))) _⦋0⦌)
    (hEdge : overcategoryVertexEdgeMap ((pullback.fst (simplicialOvercategoryProjection
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C)) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C)))).app
        (op ⦋0⦌) w) =
      SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C))) :
    fiberVertexFunctor C C w = 𝟙 C.1 := by
  have hEdgeW : (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
      (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm w)).val =
      SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C)) := by
    refine Eq.trans ?_ hEdge
    dsimp only [overcategoryVertexEdgeMap]; congr 1
    rw [simplicialOvercategoryVertexEquiv_apply_val]
    change (simplicialOvercategoryHomEquiv _ Δ[0] (SSet.yonedaEquiv.symm w ≫ pullback.fst _ _)).val = _
    rw [SSet.yonedaEquiv_symm_comp]
  have hCat : catInfinityEdgeOf (C := C) (D := C) (fiberVertexFunctor C C w) =
      SSet.const (catInfinity.vertexEquiv.symm C) := by
    rw [← opIso_edge_eq_catInfinityEdgeOf w, hEdgeW]
    have hV : (catInfinity.oppositeIso.{u + 1}.inv).app (op ⦋0⦌)
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C)) =
        opObjEquiv.symm (catInfinity.vertexEquiv.symm C) := by
      apply (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app catInfinity.oppositeIso.{u + 1}.hom).1
        inferInstance (op ⦋0⦌))
      have h1 := ConcreteCategory.congr_hom
        (NatTrans.congr_app catInfinity.oppositeIso.{u + 1}.inv_hom_id (op ⦋0⦌))
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C))
      refine h1.trans ?_
      apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
      exact (Equiv.apply_symm_apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}) _).trans
        ((catInfinity.oppositeIso_vertex (catInfinity.vertexEquiv.symm C)).trans
          (congrArg Opposite.op (Equiv.apply_symm_apply catInfinity.vertexEquiv C))).symm
    refine (congrArg (fun k ↦ (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ SSet.opFunctor.map k ≫
      (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom)
      ((SSet.const_comp _ _).trans (congrArg SSet.const hV))).trans ?_
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
  have hIdEdge : catInfinityEdgeOf (C := C) (D := C) (𝟙 C.1) =
      SSet.const (catInfinity.vertexEquiv.symm C) := by
    have hDegen := congrArg (catInfinity.edgeEquiv C C).symm (catInfinity.edgeEquiv_constantNerveEdge C)
    rw [Equiv.symm_apply_apply] at hDegen
    exact congrArg Subtype.val hDegen.symm
  exact (catInfinity.edgeEquiv C C).symm.injective (Subtype.ext (hCat.trans hIdEdge.symm))

/-- Generic fiber condition at 0-simplices: avoids transparency issues on `ambientOppositeCatInfinity`. -/
private theorem pullback_const_app_eq {A B : SSet.{v}} (p : A ⟶ B) (b : B _⦋0⦌)
    (x : (pullback p (SSet.const b : (Δ[0] : SSet.{v}) ⟶ B)) _⦋0⦌) :
    p.app (op ⦋0⦌) ((pullback.fst p (SSet.const b)).app (op ⦋0⦌) x) = b := by
  have h1 : p.app (op ⦋0⦌) ((pullback.fst p (SSet.const b)).app (op ⦋0⦌) x) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ pullback.fst p (SSet.const b) ≫ p) := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
  rw [h1, pullback.condition, ← Category.assoc, SSet.comp_const, SSet.yonedaEquiv_const]

/-- Helper: a pullback square of maps induces an isomorphism on strict vertex fibers
`pullback (pullback.snd f g) (const b) ≅ pullback f (const (g b))`. -/
private def pullbackSndFiberIso {A B C : SSet.{v}} (f : A ⟶ C) (g : B ⟶ C) (b : B _⦋0⦌) :
    pullback (pullback.snd f g) (SSet.const b : (Δ[0] : SSet.{v}) ⟶ B) ≅
      pullback f (SSet.const (g.app (op ⦋0⦌) b) : (Δ[0] : SSet.{v}) ⟶ C) := by
  have hPaste := (IsPullback.of_hasPullback (pullback.snd f g) (SSet.const b : (Δ[0] : SSet.{v}) ⟶ B)).paste_horiz
    (IsPullback.of_hasPullback f g)
  rw [SSet.const_comp] at hPaste
  exact hPaste.isoPullback

/-- Helper: `simplicialOvercategoryRestrict` preserves fibers over `ambientOppositeCatInfinity`. -/
private def overcategoryRestrictFiberIso {A B C : SSet.{v}}
    {p : B ⟶ C} {q : A ⟶ C} (k : A ⟶ B) (hk : k ≫ p = q)
    (y : (simplicialOvercategory q) _⦋0⦌) :
    let z : C _⦋0⦌ := (simplicialOvercategoryProjection q).app (op ⦋0⦌) y
    let yFib : (simplicialOvercategoryFiber q (SSet.const z)) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const y) (𝟙 _)
        (by rw [SSet.const_comp, Category.id_comp]))
    pullback (simplicialOvercategoryRestrict k hk) (SSet.const y : (Δ[0] : SSet.{v}) ⟶ _) ≅
      pullback (simplicialOvercategoryFiberRestrict k hk (SSet.const z))
        (SSet.const yFib : (Δ[0] : SSet.{v}) ⟶ _) := by
  dsimp only
  let z : C _⦋0⦌ := (simplicialOvercategoryProjection q).app (op ⦋0⦌) y
  let yFib : (simplicialOvercategoryFiber q (SSet.const z)) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const y) (𝟙 _)
      (by rw [SSet.const_comp, Category.id_comp]))
  have hyFib_fst : (SSet.const yFib : (Δ[0] : SSet.{v}) ⟶ _) ≫
      pullback.fst (simplicialOvercategoryProjection q) (SSet.const z) = SSet.const y := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    dsimp only [yFib]
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hPb : IsPullback
      (pullback.fst (simplicialOvercategoryFiberRestrict k hk (SSet.const z))
          (SSet.const yFib : (Δ[0] : SSet.{v}) ⟶ _) ≫
        pullback.fst (simplicialOvercategoryProjection p) (SSet.const z))
      (pullback.snd (simplicialOvercategoryFiberRestrict k hk (SSet.const z))
          (SSet.const yFib : (Δ[0] : SSet.{v}) ⟶ _))
      (simplicialOvercategoryRestrict k hk) (SSet.const y) := by
    refine ⟨⟨by
      rw [Category.assoc, ← simplicialOvercategoryFiberRestrict_fst, ← Category.assoc,
        pullback.condition, Category.assoc, hyFib_fst]⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun s ↦
        pullback.lift
          (pullback.lift s.fst s.snd (by
            have h1 := congrArg (· ≫ simplicialOvercategoryProjection q) s.condition
            rw [Category.assoc, simplicialOvercategoryRestrict_projection, Category.assoc,
              SSet.const_comp] at h1
            exact h1))
          s.snd
          (by
            apply pullback.hom_ext
            · rw [Category.assoc, simplicialOvercategoryFiberRestrict_fst, pullback.lift_fst_assoc,
                Category.assoc, hyFib_fst, s.condition]
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _))
        (fun s ↦ by rw [pullback.lift_fst_assoc, pullback.lift_fst])
        (fun s ↦ pullback.lift_snd _ _ _)
        (fun s m hm1 hm2 ↦ by
          apply pullback.hom_ext
          · apply pullback.hom_ext
            · rw [Category.assoc m, hm1]
              exact (pullback.lift_fst_assoc _ _ _ _).trans (pullback.lift_fst _ _ _) |>.symm
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · rw [pullback.lift_snd]; exact hm2)⟩⟩
  exact hPb.isoPullback.symm

/-- Variant of `overcategoryRestrictFiberIso` for an explicit equality `hz : proj y = z`. -/
private def overcategoryRestrictFiberIsoOfEq {A B C : SSet.{v}}
    {p : B ⟶ C} {q : A ⟶ C} (k : A ⟶ B) (hk : k ≫ p = q)
    (y : (simplicialOvercategory q) _⦋0⦌) {z : C _⦋0⦌}
    (hz : (simplicialOvercategoryProjection q).app (op ⦋0⦌) y = z) :
    pullback (simplicialOvercategoryRestrict k hk) (SSet.const y : (Δ[0] : SSet.{v}) ⟶ _) ≅
      pullback (simplicialOvercategoryFiberRestrict k hk (SSet.const z))
        (SSet.const (SSet.yonedaEquiv (pullback.lift (SSet.const y) (𝟙 _)
          (by rw [SSet.const_comp, Category.id_comp, hz]))) : (Δ[0] : SSet.{v}) ⟶ _) := by
  subst hz
  exact overcategoryRestrictFiberIso k hk y

private theorem overcategoryRestrictFiberIsoOfEq_hom_fst {A B C : SSet.{v}}
    {p : B ⟶ C} {q : A ⟶ C} (k : A ⟶ B) (hk : k ≫ p = q)
    (y : (simplicialOvercategory q) _⦋0⦌) {z : C _⦋0⦌}
    (hz : (simplicialOvercategoryProjection q).app (op ⦋0⦌) y = z) :
    (overcategoryRestrictFiberIsoOfEq k hk y hz).hom ≫
      pullback.fst (simplicialOvercategoryFiberRestrict k hk (SSet.const z)) _ ≫
      pullback.fst (simplicialOvercategoryProjection p) (SSet.const z) =
      pullback.fst (simplicialOvercategoryRestrict k hk) (SSet.const y) := by
  subst hz
  dsimp only [overcategoryRestrictFiberIsoOfEq, overcategoryRestrictFiberIso]
  exact IsPullback.isoPullback_inv_fst _

/-- Helper: strict fiber of `componentSubcomplexMap q hMap` over `b : componentSubcomplex B PB`
is canonically isomorphic to `componentSubcomplex (pullback q (const b.1)) (PA ∘ fst)`. -/
private def componentSubcomplexMapFiberIso {A B : SSet.{v}} (q : A ⟶ B)
    {PA : A _⦋0⦌ → Prop} {PB : B _⦋0⦌ → Prop}
    (hMap : ∀ a, PA a → PB (q.app (op ⦋0⦌) a))
    (b : (componentSubcomplex B PB : SSet.{v}) _⦋0⦌) :
    pullback (componentSubcomplexMap q hMap) (SSet.const b : (Δ[0] : SSet.{v}) ⟶ _) ≅
      (componentSubcomplex (pullback q (SSet.const b.1 : (Δ[0] : SSet.{v}) ⟶ B))
        (fun x ↦ PA ((pullback.fst q (SSet.const b.1)).app (op ⦋0⦌) x)) : SSet.{v}) := by
  let Pb := pullback q (SSet.const b.1 : (Δ[0] : SSet.{v}) ⟶ B)
  let P' : Pb _⦋0⦌ → Prop := fun x ↦ PA ((pullback.fst q (SSet.const b.1)).app (op ⦋0⦌) x)
  have hPb : IsPullback
      (componentSubcomplexMap (pullback.fst q (SSet.const b.1)) (fun _ hx ↦ hx))
      ((componentSubcomplex Pb P').ι ≫ pullback.snd q (SSet.const b.1))
      (componentSubcomplexMap q hMap) (SSet.const b) := by
    refine ⟨⟨by
      apply (cancel_mono (componentSubcomplex B PB).ι).1
      rw [Category.assoc, componentSubcomplexMap_ι, ← Category.assoc, componentSubcomplexMap_ι,
        Category.assoc, pullback.condition, Category.assoc, SSet.const_comp]; rfl⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun s ↦ Subcomplex.lift
        (pullback.lift (s.fst ≫ (componentSubcomplex A PA).ι) s.snd (by
          have h := congrArg (· ≫ (componentSubcomplex B PB).ι) s.condition
          rw [Category.assoc, componentSubcomplexMap_ι, Category.assoc, SSet.const_comp] at h
          exact h))
        (by
          rw [range_le_componentSubcomplex_iff]; intro t; dsimp only [P']
          have hLift : pullback.lift (s.fst ≫ (componentSubcomplex A PA).ι) s.snd (by
                have h := congrArg (· ≫ (componentSubcomplex B PB).ι) s.condition
                rw [Category.assoc, componentSubcomplexMap_ι, Category.assoc, SSet.const_comp] at h
                exact h) ≫ pullback.fst q (SSet.const b.1) = s.fst ≫ (componentSubcomplex A PA).ι :=
            pullback.lift_fst _ _ _
          have h1 : (pullback.fst q (SSet.const b.1)).app (op ⦋0⦌)
              ((pullback.lift (s.fst ≫ (componentSubcomplex A PA).ι) s.snd (by
                have h := congrArg (· ≫ (componentSubcomplex B PB).ι) s.condition
                rw [Category.assoc, componentSubcomplexMap_ι, Category.assoc, SSet.const_comp] at h
                exact h)).app (op ⦋0⦌) t) =
              (componentSubcomplex A PA).ι.app (op ⦋0⦌) (s.fst.app (op ⦋0⦌) t) :=
            ConcreteCategory.congr_hom (NatTrans.congr_app hLift (op ⦋0⦌)) t
          rw [h1]
          have hv0 := (mem_componentSubcomplex_iff.1 (s.fst.app (op ⦋0⦌) t).2) 0
          have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by decide
          rw [hid, op_id, A.map_id] at hv0; exact hv0))
        (fun s ↦ by
          apply (cancel_mono (componentSubcomplex A PA).ι).1
          rw [Category.assoc]
          refine (congrArg (Subcomplex.lift _ _ ≫ ·)
            (componentSubcomplexMap_ι (pullback.fst q (SSet.const b.1)) (fun _ hx ↦ hx))).trans ?_
          rw [← Category.assoc]
          exact (congrArg (· ≫ pullback.fst q (SSet.const b.1)) (Subcomplex.lift_ι _ _)).trans
            (pullback.lift_fst _ _ _))
        (fun s ↦ by rw [← Category.assoc, Subcomplex.lift_ι, pullback.lift_snd])
        (fun s m hm1 hm2 ↦ by
          apply (cancel_mono (componentSubcomplex Pb P').ι).1
          rw [Subcomplex.lift_ι]; apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst,
              ← componentSubcomplexMap_ι (pullback.fst q (SSet.const b.1)) (fun _ hx ↦ hx),
              ← Category.assoc, hm1]
          · rw [Category.assoc, pullback.lift_snd, hm2])⟩⟩
  exact hPb.isoPullback.symm

/-- Generic fiber-square comparison: transports `HasSimplicialHomotopyInverse` across
`componentSubcomplexFiberIso ≪≫ componentSubcomplexIsoOfIso ≪≫ componentSubcomplexMapFiberIso.symm`
without unfolding diagram-specific definitions in the kernel. -/
private theorem partAFiberIsoSquare {S E_Q_raw E_L_raw F_Q F_L F_X O_Q O_L : SSet.{v}}
    {pQ : E_Q_raw ⟶ S} {pL : E_L_raw ⟶ S} {ev_raw : E_Q_raw ⟶ E_L_raw}
    {P_EQ : E_Q_raw _⦋0⦌ → Prop} {P_EL : E_L_raw _⦋0⦌ → Prop}
    {hMapQL : ∀ x, P_EQ x → P_EL (ev_raw.app (op ⦋0⦌) x)}
    {hEv_proj : componentSubcomplexMap ev_raw hMapQL ≫
      (componentSubcomplex E_L_raw P_EL).ι ≫ pL = (componentSubcomplex E_Q_raw P_EQ).ι ≫ pQ}
    {res_QX_f : F_Q ⟶ F_X} {res_LX_f : F_L ⟶ F_X} {res_QL_f : F_Q ⟶ F_L}
    {P_Q_f : F_Q _⦋0⦌ → Prop} {P_L_f : F_L _⦋0⦌ → Prop} {P_X_f : F_X _⦋0⦌ → Prop}
    {hMapQL_f : ∀ x, P_Q_f x → P_L_f (res_QL_f.app (op ⦋0⦌) x)}
    {hMapQX_f : ∀ x, P_Q_f x → P_X_f (res_QX_f.app (op ⦋0⦌) x)}
    {hMapLX_f : ∀ x, P_L_f x → P_X_f (res_LX_f.app (op ⦋0⦌) x)}
    {hComm_f : componentSubcomplexMap res_QL_f hMapQL_f ≫ componentSubcomplexMap res_LX_f hMapLX_f =
      componentSubcomplexMap res_QX_f hMapQX_f}
    {v : S _⦋0⦌} {φ : (componentSubcomplex F_X P_X_f : SSet.{v}) _⦋0⦌}
    (eRawQ : pullback pQ (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S) ≅
      pullback res_QX_f (SSet.const φ.1 : (Δ[0] : SSet.{v}) ⟶ F_X))
    (eRawL : pullback pL (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S) ≅
      pullback res_LX_f (SSet.const φ.1 : (Δ[0] : SSet.{v}) ⟶ F_X))
    (hPQ_iff : ∀ x, P_EQ ((pullback.fst pQ (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)).app (op ⦋0⦌) x) ↔
      P_Q_f ((pullback.fst res_QX_f (SSet.const φ.1 : (Δ[0] : SSet.{v}) ⟶ F_X)).app (op ⦋0⦌)
        (eRawQ.hom.app (op ⦋0⦌) x)))
    (hPL_iff : ∀ x, P_EL ((pullback.fst pL (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)).app (op ⦋0⦌) x) ↔
      P_L_f ((pullback.fst res_LX_f (SSet.const φ.1 : (Δ[0] : SSet.{v}) ⟶ F_X)).app (op ⦋0⦌)
        (eRawL.hom.app (op ⦋0⦌) x)))
    (gQ : E_Q_raw ⟶ O_Q) (gL : E_L_raw ⟶ O_L) (rQL : O_Q ⟶ O_L)
    (jQ : F_Q ⟶ O_Q) (jL : F_L ⟶ O_L)
    (hEv_g : ev_raw ≫ gL = gQ ≫ rQL)
    (hRes_j : res_QL_f ≫ jL = jQ ≫ rQL)
    (hRawQ_fst : eRawQ.hom ≫ pullback.fst res_QX_f (SSet.const φ.1 : (Δ[0] : SSet.{v}) ⟶ F_X) ≫ jQ =
      pullback.fst pQ (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S) ≫ gQ)
    (hRawL_fst : eRawL.hom ≫ pullback.fst res_LX_f (SSet.const φ.1 : (Δ[0] : SSet.{v}) ⟶ F_X) ≫ jL =
      pullback.fst pL (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S) ≫ gL)
    (hMonoJL : ∀ {T : SSet.{v}} (a b : T ⟶ F_L), a ≫ jL = b ≫ jL → a = b)
    (hRF_Q : rightFibrations ((componentSubcomplex E_Q_raw P_EQ).ι ≫ pQ))
    (hRF_L : rightFibrations ((componentSubcomplex E_L_raw P_EL).ι ≫ pL))
    (hHI_f : HasSimplicialHomotopyInverse (vertexFiberMap
      (componentSubcomplexMap res_QX_f hMapQX_f) (componentSubcomplexMap res_LX_f hMapLX_f)
      (componentSubcomplexMap res_QL_f hMapQL_f) hComm_f (SSet.const φ))) :
    HasSimplicialHomotopyInverse (vertexFiberMap _ _
      (componentSubcomplexMap ev_raw hMapQL) hEv_proj (SSet.const v)) := by
  let ev_QL := componentSubcomplexMap ev_raw hMapQL
  let Ψ_f := componentSubcomplexMap res_QL_f (show ∀ w, P_Q_f w → P_L_f (res_QL_f.app (op ⦋0⦌) w) from hMapQL_f)
  let πQ_f := componentSubcomplexMap res_QX_f (show ∀ w, P_Q_f w → P_X_f (res_QX_f.app (op ⦋0⦌) w) from hMapQX_f)
  let πL_f := componentSubcomplexMap res_LX_f (show ∀ w, P_L_f w → P_X_f (res_LX_f.app (op ⦋0⦌) w) from hMapLX_f)
  let PQ_raw := fun x ↦ P_EQ ((pullback.fst pQ (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)).app (op ⦋0⦌) x)
  let PL_raw := fun x ↦ P_EL ((pullback.fst pL (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)).app (op ⦋0⦌) x)
  let PQ_fib := fun x ↦ P_Q_f ((pullback.fst res_QX_f (SSet.const φ.1 : (Δ[0] : SSet.{v}) ⟶ F_X)).app (op ⦋0⦌) x)
  let PL_fib := fun x ↦ P_L_f ((pullback.fst res_LX_f (SSet.const φ.1 : (Δ[0] : SSet.{v}) ⟶ F_X)).app (op ⦋0⦌) x)
  let eQ : pullback ((componentSubcomplex E_Q_raw P_EQ).ι ≫ pQ) (SSet.const v) ≅
      pullback πQ_f (SSet.const φ) :=
    componentSubcomplexFiberIso pQ P_EQ v ≪≫
      componentSubcomplexIsoOfIso eRawQ hPQ_iff ≪≫
      (componentSubcomplexMapFiberIso res_QX_f hMapQX_f φ).symm
  let eL : pullback ((componentSubcomplex E_L_raw P_EL).ι ≫ pL) (SSet.const v) ≅
      pullback πL_f (SSet.const φ) :=
    componentSubcomplexFiberIso pL P_EL v ≪≫
      componentSubcomplexIsoOfIso eRawL hPL_iff ≪≫
      (componentSubcomplexMapFiberIso res_LX_f hMapLX_f φ).symm
  have hQ_chain : eQ.hom ≫ pullback.fst πQ_f (SSet.const φ) ≫ (componentSubcomplex F_Q P_Q_f).ι ≫ jQ =
      pullback.fst _ (SSet.const v) ≫ (componentSubcomplex E_Q_raw P_EQ).ι ≫ gQ := by
    have h1 : (componentSubcomplexMapFiberIso res_QX_f hMapQX_f φ).inv ≫ pullback.fst πQ_f (SSet.const φ) ≫
        (componentSubcomplex F_Q P_Q_f).ι =
        (componentSubcomplex _ PQ_fib).ι ≫ pullback.fst res_QX_f (SSet.const φ.1) := by
      dsimp only [componentSubcomplexMapFiberIso]
      rw [Iso.symm_inv, ← Category.assoc, IsPullback.isoPullback_hom_fst, componentSubcomplexMap_ι]
    have h2 : (componentSubcomplexIsoOfIso eRawQ hPQ_iff).hom ≫ (componentSubcomplex _ PQ_fib).ι =
        (componentSubcomplex _ PQ_raw).ι ≫ eRawQ.hom :=
      componentSubcomplexMap_ι eRawQ.hom (fun x hx ↦ (hPQ_iff x).1 hx)
    have h3 : (componentSubcomplexFiberIso pQ P_EQ v).hom ≫
        (componentSubcomplex _ PQ_raw).ι ≫ pullback.fst pQ (SSet.const v) =
        pullback.fst _ (SSet.const v) ≫ (componentSubcomplex E_Q_raw P_EQ).ι := by
      dsimp only [componentSubcomplexFiberIso, PQ_raw]
      rw [← componentSubcomplexMap_ι (pullback.fst pQ (SSet.const v)) (fun _ hx ↦ hx),
        ← Category.assoc, Iso.symm_hom, IsPullback.isoPullback_inv_fst]
    calc eQ.hom ≫ pullback.fst πQ_f (SSet.const φ) ≫ (componentSubcomplex F_Q P_Q_f).ι ≫ jQ
      _ = (componentSubcomplexFiberIso pQ P_EQ v).hom ≫ (componentSubcomplexIsoOfIso eRawQ hPQ_iff).hom ≫
            ((componentSubcomplexMapFiberIso res_QX_f hMapQX_f φ).inv ≫ pullback.fst πQ_f (SSet.const φ) ≫
              (componentSubcomplex F_Q P_Q_f).ι) ≫ jQ := by
          simp only [eQ, Iso.trans_hom, Iso.symm_hom, Category.assoc]
      _ = (componentSubcomplexFiberIso pQ P_EQ v).hom ≫
            ((componentSubcomplexIsoOfIso eRawQ hPQ_iff).hom ≫ (componentSubcomplex _ PQ_fib).ι) ≫
            pullback.fst res_QX_f (SSet.const φ.1) ≫ jQ := by
          rw [h1]; simp only [Category.assoc]
      _ = (componentSubcomplexFiberIso pQ P_EQ v).hom ≫ (componentSubcomplex _ PQ_raw).ι ≫
            (eRawQ.hom ≫ pullback.fst res_QX_f (SSet.const φ.1) ≫ jQ) := by
          rw [h2]; simp only [Category.assoc]
      _ = ((componentSubcomplexFiberIso pQ P_EQ v).hom ≫ (componentSubcomplex _ PQ_raw).ι ≫
            pullback.fst pQ (SSet.const v)) ≫ gQ := by
          rw [hRawQ_fst]; simp only [Category.assoc]
      _ = pullback.fst _ (SSet.const v) ≫ (componentSubcomplex E_Q_raw P_EQ).ι ≫ gQ := by
          rw [h3, Category.assoc]
  have hL_chain : eL.hom ≫ pullback.fst πL_f (SSet.const φ) ≫ (componentSubcomplex F_L P_L_f).ι ≫ jL =
      pullback.fst _ (SSet.const v) ≫ (componentSubcomplex E_L_raw P_EL).ι ≫ gL := by
    have h1 : (componentSubcomplexMapFiberIso res_LX_f hMapLX_f φ).inv ≫ pullback.fst πL_f (SSet.const φ) ≫
        (componentSubcomplex F_L P_L_f).ι =
        (componentSubcomplex _ PL_fib).ι ≫ pullback.fst res_LX_f (SSet.const φ.1) := by
      dsimp only [componentSubcomplexMapFiberIso]
      rw [Iso.symm_inv, ← Category.assoc, IsPullback.isoPullback_hom_fst, componentSubcomplexMap_ι]
    have h2 : (componentSubcomplexIsoOfIso eRawL hPL_iff).hom ≫ (componentSubcomplex _ PL_fib).ι =
        (componentSubcomplex _ PL_raw).ι ≫ eRawL.hom :=
      componentSubcomplexMap_ι eRawL.hom (fun x hx ↦ (hPL_iff x).1 hx)
    have h3 : (componentSubcomplexFiberIso pL P_EL v).hom ≫
        (componentSubcomplex _ PL_raw).ι ≫ pullback.fst pL (SSet.const v) =
        pullback.fst _ (SSet.const v) ≫ (componentSubcomplex E_L_raw P_EL).ι := by
      dsimp only [componentSubcomplexFiberIso, PL_raw]
      rw [← componentSubcomplexMap_ι (pullback.fst pL (SSet.const v)) (fun _ hx ↦ hx),
        ← Category.assoc, Iso.symm_hom, IsPullback.isoPullback_inv_fst]
    calc eL.hom ≫ pullback.fst πL_f (SSet.const φ) ≫ (componentSubcomplex F_L P_L_f).ι ≫ jL
      _ = (componentSubcomplexFiberIso pL P_EL v).hom ≫ (componentSubcomplexIsoOfIso eRawL hPL_iff).hom ≫
            ((componentSubcomplexMapFiberIso res_LX_f hMapLX_f φ).inv ≫ pullback.fst πL_f (SSet.const φ) ≫
              (componentSubcomplex F_L P_L_f).ι) ≫ jL := by
          simp only [eL, Iso.trans_hom, Iso.symm_hom, Category.assoc]
      _ = (componentSubcomplexFiberIso pL P_EL v).hom ≫
            ((componentSubcomplexIsoOfIso eRawL hPL_iff).hom ≫ (componentSubcomplex _ PL_fib).ι) ≫
            pullback.fst res_LX_f (SSet.const φ.1) ≫ jL := by
          rw [h1]; simp only [Category.assoc]
      _ = (componentSubcomplexFiberIso pL P_EL v).hom ≫ (componentSubcomplex _ PL_raw).ι ≫
            (eRawL.hom ≫ pullback.fst res_LX_f (SSet.const φ.1) ≫ jL) := by
          rw [h2]; simp only [Category.assoc]
      _ = ((componentSubcomplexFiberIso pL P_EL v).hom ≫ (componentSubcomplex _ PL_raw).ι ≫
            pullback.fst pL (SSet.const v)) ≫ gL := by
          rw [hRawL_fst]; simp only [Category.assoc]
      _ = pullback.fst _ (SSet.const v) ≫ (componentSubcomplex E_L_raw P_EL).ι ≫ gL := by
          rw [h3, Category.assoc]
  have hSq : vertexFiberMap _ _ ev_QL hEv_proj (SSet.const v) ≫ eL.hom =
      eQ.hom ≫ vertexFiberMap πQ_f πL_f Ψ_f hComm_f (SSet.const φ) := by
    apply pullback.hom_ext
    · apply (cancel_mono (componentSubcomplex F_L P_L_f).ι).1
      apply hMonoJL
      simp only [Category.assoc]
      rw [hL_chain]
      have hLHS : vertexFiberMap _ _ ev_QL hEv_proj (SSet.const v) ≫
          pullback.fst _ (SSet.const v) ≫ (componentSubcomplex E_L_raw P_EL).ι ≫ gL =
          pullback.fst _ (SSet.const v) ≫ (componentSubcomplex E_Q_raw P_EQ).ι ≫ gQ ≫ rQL := by
        calc vertexFiberMap _ _ ev_QL hEv_proj (SSet.const v) ≫
              pullback.fst _ (SSet.const v) ≫ (componentSubcomplex E_L_raw P_EL).ι ≫ gL
          _ = (vertexFiberMap _ _ ev_QL hEv_proj (SSet.const v) ≫ pullback.fst _ (SSet.const v)) ≫
                (componentSubcomplex E_L_raw P_EL).ι ≫ gL := by simp only [Category.assoc]
          _ = pullback.fst _ (SSet.const v) ≫ (ev_QL ≫ (componentSubcomplex E_L_raw P_EL).ι) ≫ gL := by
              rw [show vertexFiberMap _ _ ev_QL hEv_proj (SSet.const v) ≫ pullback.fst _ (SSet.const v) =
                pullback.fst _ (SSet.const v) ≫ ev_QL from pullback.lift_fst _ _ _]
              simp only [Category.assoc]
          _ = pullback.fst _ (SSet.const v) ≫ (componentSubcomplex E_Q_raw P_EQ).ι ≫ (ev_raw ≫ gL) := by
              rw [componentSubcomplexMap_ι]; simp only [Category.assoc]
          _ = pullback.fst _ (SSet.const v) ≫ (componentSubcomplex E_Q_raw P_EQ).ι ≫ gQ ≫ rQL := by
              rw [hEv_g]
      have hRHS : eQ.hom ≫ vertexFiberMap πQ_f πL_f Ψ_f hComm_f (SSet.const φ) ≫
          pullback.fst πL_f (SSet.const φ) ≫ (componentSubcomplex F_L P_L_f).ι ≫ jL =
          pullback.fst _ (SSet.const v) ≫ (componentSubcomplex E_Q_raw P_EQ).ι ≫ gQ ≫ rQL := by
        calc eQ.hom ≫ vertexFiberMap πQ_f πL_f Ψ_f hComm_f (SSet.const φ) ≫
              pullback.fst πL_f (SSet.const φ) ≫ (componentSubcomplex F_L P_L_f).ι ≫ jL
          _ = eQ.hom ≫ (vertexFiberMap πQ_f πL_f Ψ_f hComm_f (SSet.const φ) ≫ pullback.fst πL_f (SSet.const φ)) ≫
                (componentSubcomplex F_L P_L_f).ι ≫ jL := by simp only [Category.assoc]
          _ = eQ.hom ≫ pullback.fst πQ_f (SSet.const φ) ≫ (Ψ_f ≫ (componentSubcomplex F_L P_L_f).ι) ≫ jL := by
              rw [show vertexFiberMap πQ_f πL_f Ψ_f hComm_f (SSet.const φ) ≫ pullback.fst πL_f (SSet.const φ) =
                pullback.fst πQ_f (SSet.const φ) ≫ Ψ_f from pullback.lift_fst _ _ _]
              simp only [Category.assoc]
          _ = eQ.hom ≫ pullback.fst πQ_f (SSet.const φ) ≫ (componentSubcomplex F_Q P_Q_f).ι ≫ (res_QL_f ≫ jL) := by
              rw [componentSubcomplexMap_ι]; simp only [Category.assoc]
          _ = (eQ.hom ≫ pullback.fst πQ_f (SSet.const φ) ≫ (componentSubcomplex F_Q P_Q_f).ι ≫ jQ) ≫ rQL := by
              rw [hRes_j]; simp only [Category.assoc]
          _ = pullback.fst _ (SSet.const v) ≫ (componentSubcomplex E_Q_raw P_EQ).ι ≫ gQ ≫ rQL := by
              rw [hQ_chain]; simp only [Category.assoc]
      exact hLHS.trans hRHS.symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have : (pullback ((componentSubcomplex E_Q_raw P_EQ).ι ≫ pQ) (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hRF_Q (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)
  have : (pullback ((componentSubcomplex E_L_raw P_EL).ι ≫ pL) (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hRF_L (SSet.const v : (Δ[0] : SSet.{v}) ⟶ S)
  have : (pullback πQ_f (SSet.const φ)).KanComplex := kanComplex_of_iso eQ.symm
  have : (pullback πL_f (SSet.const φ)).KanComplex := kanComplex_of_iso eL.symm
  exact hasSimplicialHomotopyInverse_of_iso_square
    (vertexFiberMap πQ_f πL_f Ψ_f hComm_f (SSet.const φ))
    (vertexFiberMap ((componentSubcomplex E_Q_raw P_EQ).ι ≫ pQ)
      ((componentSubcomplex E_L_raw P_EL).ι ≫ pL) ev_QL hEv_proj (SSet.const v)) eQ.inv eL.inv (by
    rw [Iso.comp_inv_eq, Category.assoc, hSq, Iso.inv_hom_id_assoc]) hHI_f

/-- Generic backward-closure lemma along an edge of `pullback resX (sliceOverXOp hX)`:
extracts the homotopy `fiberVertexFunctor A C_V1 wx ~ fiberVertexFunctor A C_V2 wy ≫ f`
for an inverse-image functor `f : C_V2 ⟶ C_V1`. -/
private theorem partABackwardEdge {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {K : SSet.{u + 2}} (D : K ⟶ ambientOppositeCatInfinity.{u + 1})
    (A : SmallQuasicategory.{u + 1})
    (kX kA : (Δ[0] : SSet.{u + 2}) ⟶ K)
    (hkX : kX ≫ D = SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from
      op (⟨X, hX.quasicategory_ambient⟩ : SmallQuasicategory.{u + 1}))))
    (hkA : kA ≫ D = SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A)))
    {x y : (pullback (simplicialOvercategoryRestrict kX hkX) (sliceOverXOp hX)) _⦋0⦌}
    (e : Edge x y) :
    let resX := simplicialOvercategoryRestrict kX hkX
    let resA := simplicialOvercategoryRestrict kA hkA
    let V₁ : X _⦋0⦌ := ((pullback.snd resX (sliceOverXOp hX)).app (op ⦋0⦌) x).down
    let V₂ : X _⦋0⦌ := ((pullback.snd resX (sliceOverXOp hX)).app (op ⦋0⦌) y).down
    let C_V₁ := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
      (op ⦋0⦌) (sliceBaseOpVertex V₁))
    let C_V₂ := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
      (op ⦋0⦌) (sliceBaseOpVertex V₂))
    ∀ (wy : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V₂))
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A))) _⦋0⦌),
      (pullback.fst (simplicialOvercategoryProjection
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A)) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V₂)))).app
        (op ⦋0⦌) wy = resA.app (op ⦋0⦌) ((pullback.fst resX (sliceOverXOp hX)).app (op ⦋0⦌) y) →
      ∃ (wx : (HigherToposTheory.rightMappingSpace
          (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V₁))
          (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A))) _⦋0⦌)
        (f : C_V₂.1 ⟶ C_V₁.1),
        (pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A)) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V₁)))).app
          (op ⦋0⦌) wx = resA.app (op ⦋0⦌) ((pullback.fst resX (sliceOverXOp hX)).app (op ⦋0⦌) x) ∧
        IsInverseImageFunctor f ∧
        AreHomotopic (fiberVertexFunctor A C_V₁ wx) (fiberVertexFunctor A C_V₂ wy ≫ f) := by
  dsimp only
  let resX := simplicialOvercategoryRestrict kX hkX
  let resA := simplicialOvercategoryRestrict kA hkA
  let eMap : (Δ[1] : SSet.{u + 2}) ⟶ pullback resX (sliceOverXOp hX) := SSet.yonedaEquiv.symm e.edge
  let eS : (Δ[1] : SSet.{u + 2}) ⟶ sliceBase X := eMap ≫ pullback.snd resX (sliceOverXOp hX)
  obtain ⟨hV1, hV2⟩ := edge_map_src_tgt (pullback.snd resX (sliceOverXOp hX)) e
  obtain ⟨f, hf_inv, hf_edge⟩ := sliceOverXOp_edge_isInverseImage hX eS
  let eA : (Δ[1] : SSet.{u + 2}) ⟶ simplicialOvercategory (SSet.const (coherentNerveVertex
      (show ambientOppositeQuasicategories.{u + 1} from op A)) :
      (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
    eMap ≫ pullback.fst resX (sliceOverXOp hX) ≫ resA
  have heA_proj : eA ≫ simplicialOvercategoryProjection _ =
      eS ≫ sliceOverXOp hX ≫ simplicialOvercategoryProjection _ := by
    dsimp only [eA, eS]
    rw [Category.assoc, Category.assoc, simplicialOvercategoryRestrict_projection,
      ← simplicialOvercategoryRestrict_projection kX hkX,
      ← Category.assoc (pullback.fst resX (sliceOverXOp hX)), pullback.condition,
      Category.assoc, Category.assoc]
  have hSrcA : (eA ≫ simplicialOvercategoryProjection _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op
        (catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
          (op ⦋0⦌) (sliceBaseOpVertex (eS.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).down)))) := by
    rw [heA_proj]; exact (sliceOverXOp_vertex_edge hX _).1
  have hTgtA : (eA ≫ simplicialOvercategoryProjection _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op
        (catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
          (op ⦋0⦌) (sliceBaseOpVertex (eS.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).down)))) := by
    rw [heA_proj]; exact (sliceOverXOp_vertex_edge hX _).1
  have hAre := areHomotopic_of_overcategory_edge eA hSrcA hTgtA f
    ((congrArg (fun k ↦ (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
      SSet.opFunctor.map (k ≫ catInfinity.oppositeIso.{u + 1}.inv) ≫
      (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom) heA_proj).trans hf_edge)
  obtain ⟨hδ1_A, hδ0_A⟩ := delta_edge_map_src_tgt (pullback.fst resX (sliceOverXOp hX) ≫ resA) e
  have hAux : ∀ (v₁ v₂ : (sliceBase X) _⦋0⦌) (hv₁ : eS.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v₁)
      (hv₂ : eS.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v₂),
      let C₁ := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
        (op ⦋0⦌) (sliceBaseOpVertex v₁.down))
      let C₂ := catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
        (op ⦋0⦌) (sliceBaseOpVertex v₂.down))
      ∀ (wy : (HigherToposTheory.rightMappingSpace
          (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C₂))
          (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A))) _⦋0⦌),
        (pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A)) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C₂)))).app
          (op ⦋0⦌) wy = resA.app (op ⦋0⦌) ((pullback.fst resX (sliceOverXOp hX)).app (op ⦋0⦌) y) →
        ∃ (wx : (HigherToposTheory.rightMappingSpace
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C₁))
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A))) _⦋0⦌)
          (f' : C₂.1 ⟶ C₁.1),
          (pullback.fst (simplicialOvercategoryProjection
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A)) :
              (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C₁)))).app
            (op ⦋0⦌) wx = resA.app (op ⦋0⦌) ((pullback.fst resX (sliceOverXOp hX)).app (op ⦋0⦌) x) ∧
          IsInverseImageFunctor f' ∧
          AreHomotopic (fiberVertexFunctor A C₁ wx) (fiberVertexFunctor A C₂ wy ≫ f') := by
    intro v₁ v₂ hv₁ hv₂; subst hv₁ hv₂; dsimp only; intro wy hwy_fst
    have hTgtCond : (stdSimplex.δ (0 : Fin 2) ≫ eA) ≫ simplicialOvercategoryProjection _ =
        𝟙 (Δ[0] : SSet.{u + 2}) ≫ SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from
          op (catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
            (op ⦋0⦌) (sliceBaseOpVertex (eS.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).down))))) := by
      rw [Category.assoc, Category.id_comp]
      have hδ0 : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) =
          SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply stdSimplex.obj₀Equiv.injective; rfl
      rw [hδ0, SSet.const_comp, hTgtA]
    have hwy_eq : SSet.yonedaEquiv (pullback.lift (stdSimplex.δ (0 : Fin 2) ≫ eA) (𝟙 _) hTgtCond) = wy := by
      apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
      · rw [Equiv.symm_apply_apply, pullback.lift_fst]
        apply SSet.yonedaEquiv.injective
        exact hδ0_A.trans (hwy_fst.symm.trans ((SSet.yonedaEquiv_comp _ _).trans
          (congrArg _ (Equiv.apply_symm_apply _ _))).symm)
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hwy_eq] at hAre
    refine ⟨_, f, ?_, hf_inv, hAre⟩
    exact ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _))).trans hδ1_A
  exact hAux _ _ hV1 hV2

/-! #### Named opaque definitions for the Part A spaces (keeps kernel checking fast) -/

private abbrev partAX_qc {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    SmallQuasicategory.{u + 1} :=
  ⟨X, hX.quasicategory_ambient⟩

private abbrev partAC {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (V : X _⦋0⦌) :
    SmallQuasicategory.{u + 1} :=
  catInfinity.vertexEquiv ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app
    (op ⦋0⦌) (sliceBaseOpVertex V))

private theorem partAC_isInfinityTopos {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (V : X _⦋0⦌) : IsInfinityTopos.{u, u + 1} (partAC hX V).1 :=
  (mem_LTop_vertex_iff _).1 ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι).app
    (op ⦋0⦌) (sliceBaseOpVertex V)).2

private def partAp {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (U : X _⦋0⦌) :
    X ⟶ (partAC hX U).1 :=
  let vU := (etaleSliceFunctor hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
  let eL_U := (undercategoryVertexEdge (etaleVertex hX) vU).map EtaleSliceFunctor.lTopEt.{u}.ι
  have hDomU : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) eL_U.edge.1)).1 = X := by
    have h1 : (largeCatInfinity.{u}).δ (1 : Fin 2) eL_U.edge.1 = (lTopVertex (LTopStrict.of hX)).1 :=
      congrArg Subtype.val eL_U.src_eq
    exact congrArg Subtype.val ((congrArg catInfinity.vertexEquiv h1).trans
      (vertexEquiv_lTopVertex (LTopStrict.of hX)))
  have hCodU : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) eL_U.edge.1)).1 =
      (partAC hX U).1 := by
    have hpU : (simplicialUndercategoryProjection _).app (op ⦋0⦌) vU =
        (sliceClassifier hX).app (op ⦋0⦌) (sliceBaseOpVertex U) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (etaleSliceFunctor_comp_projection hX) (op ⦋0⦌)) _
    have h1 : (largeCatInfinity.{u}).δ (0 : Fin 2) eL_U.edge.1 =
        ((sliceClassifier hX ≫ EtaleSliceFunctor.lTopEt.{u}.ι ≫ LTop.{u}.ι).app (op ⦋0⦌) (sliceBaseOpVertex U)) :=
      congrArg (fun z ↦ z.1.1) ((undercategoryVertexEdge (etaleVertex hX) vU).tgt_eq.trans hpU)
    exact congrArg (fun z ↦ (catInfinity.vertexEquiv z).1) h1
  eqToHom hDomU.symm ≫ lTopEdgeInverseImage eL_U ≫ eqToHom hCodU

private def partAQ {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    nerve SqPoset.{u + 2} ⟶ ambientOppositeCatInfinity.{u + 1} :=
  sqDiagram (X := partAX_qc hX) (C_U := partAC hX U) (partAp hX U) U' δ_U

private def partAQL {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    nerve LPoset.{u + 2} ⟶ ambientOppositeCatInfinity.{u + 1} :=
  nerveMap lPosetToSq.{u + 2}.monotone.functor ≫ partAQ hX U U' δ_U

private theorem partA_hQX {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    (SSet.const (nerveEquiv.symm sqTopRight.{u + 2}) : (Δ[0] : SSet.{u + 2}) ⟶ _) ≫ partAQ hX U U' δ_U =
      SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAX_qc hX))) := by
  apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
  rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl

private theorem partA_hQC {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    (SSet.const (nerveEquiv.symm sqBot.{u + 2}) : (Δ[0] : SSet.{u + 2}) ⟶ _) ≫ partAQ hX U U' δ_U =
      SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U))) := by
  apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
  rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl

private theorem partA_hLX {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    (SSet.const (nerveEquiv.symm (lPosetOrderU.{u + 2} ⟨0⟩)) : (Δ[0] : SSet.{u + 2}) ⟶ _) ≫ partAQL hX U U' δ_U =
      SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAX_qc hX))) := by
  apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
  rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl

private theorem partA_hL1 {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    (SSet.const (nerveEquiv.symm (lPosetOrderD.{u + 2} ⟨0⟩)) : (Δ[0] : SSet.{u + 2}) ⟶ _) ≫ partAQL hX U U' δ_U =
      SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) := by
  apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
  rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl

private abbrev partAresX_Q {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    simplicialOvercategory (partAQ hX U U' δ_U) ⟶
      simplicialOvercategory (SSet.const (coherentNerveVertex
        (show ambientOppositeQuasicategories.{u + 1} from op (partAX_qc hX))) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
  simplicialOvercategoryRestrict (SSet.const (nerveEquiv.symm sqTopRight.{u + 2}) : (Δ[0] : SSet.{u + 2}) ⟶ _)
    (partA_hQX hX U U' δ_U)

private abbrev partAresC_Q {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    simplicialOvercategory (partAQ hX U U' δ_U) ⟶
      simplicialOvercategory (SSet.const (coherentNerveVertex
        (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U))) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
  simplicialOvercategoryRestrict (SSet.const (nerveEquiv.symm sqBot.{u + 2}) : (Δ[0] : SSet.{u + 2}) ⟶ _)
    (partA_hQC hX U U' δ_U)

private abbrev partAresX_L {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    simplicialOvercategory (partAQL hX U U' δ_U) ⟶
      simplicialOvercategory (SSet.const (coherentNerveVertex
        (show ambientOppositeQuasicategories.{u + 1} from op (partAX_qc hX))) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
  simplicialOvercategoryRestrict (SSet.const (nerveEquiv.symm (lPosetOrderU.{u + 2} ⟨0⟩)) : (Δ[0] : SSet.{u + 2}) ⟶ _)
    (partA_hLX hX U U' δ_U)

private abbrev partAres1_L {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    simplicialOvercategory (partAQL hX U U' δ_U) ⟶
      simplicialOvercategory (SSet.const (coherentNerveVertex
        (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
  simplicialOvercategoryRestrict (SSet.const (nerveEquiv.symm (lPosetOrderD.{u + 2} ⟨0⟩)) : (Δ[0] : SSet.{u + 2}) ⟶ _)
    (partA_hL1 hX U U' δ_U)

private abbrev partAres_QL {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    simplicialOvercategory (partAQ hX U U' δ_U) ⟶ simplicialOvercategory (partAQL hX U U' δ_U) :=
  simplicialOvercategoryRestrict (nerveMap lPosetToSq.{u + 2}.monotone.functor) rfl

private theorem partA_hQL_X {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    partAres_QL hX U U' δ_U ≫ partAresX_L hX U U' δ_U = partAresX_Q hX U U' δ_U :=
  simplicialOvercategoryRestrict_comp_local _ _ _ _ _ _ (by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply nerve.ext_of_isThin; funext i; fin_cases i; rfl)

private abbrev partAE_Q_raw {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) : SSet.{u + 2} :=
  pullback (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)

private abbrev partAE_L_raw {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) : SSet.{u + 2} :=
  pullback (partAresX_L hX U U' δ_U) (sliceOverXOp hX)

private def partAev_QL_raw {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    partAE_Q_raw hX U U' δ_U ⟶ partAE_L_raw hX U U' δ_U :=
  pullback.lift (pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX) ≫ partAres_QL hX U U' δ_U)
    (pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX))
    (by rw [Category.assoc, partA_hQL_X, pullback.condition])

private def partAP_EQ {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U'))
    (x : (partAE_Q_raw hX U U' δ_U) _⦋0⦌) : Prop :=
  let V : X _⦋0⦌ := ((pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) x).down
  let C_V := partAC hX V
  let yC := (partAresC_Q hX U U' δ_U).app (op ⦋0⦌)
    ((pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) x)
  ∃ w : (HigherToposTheory.rightMappingSpace
    (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V))
    (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U)))) _⦋0⦌,
    (pullback.fst (simplicialOvercategoryProjection
      (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U))) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
      (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V)))).app
      (op ⦋0⦌) w = yC ∧
    IsInverseImageFunctor (fiberVertexFunctor (partAC hX U) C_V w)

private def partAP_EL {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U'))
    (x : (partAE_L_raw hX U U' δ_U) _⦋0⦌) : Prop :=
  let V : X _⦋0⦌ := ((pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) x).down
  let C_V := partAC hX V
  let y1 := (partAres1_L hX U U' δ_U).app (op ⦋0⦌)
    ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) x)
  ∃ w : (HigherToposTheory.rightMappingSpace
    (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V))
    (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌,
    (pullback.fst (simplicialOvercategoryProjection
      (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
      (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V)))).app
      (op ⦋0⦌) w = y1 ∧
    IsFinal C_V.1 ((fiberVertexFunctor qcArrow.{u} C_V w).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))

private theorem partAev_QL_raw_fst {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    partAev_QL_raw hX U U' δ_U ≫ pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) =
      pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX) ≫ partAres_QL hX U U' δ_U :=
  pullback.lift_fst _ _ _

private theorem partA_hQDelta_homotopic {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U'))
    (x : (partAE_Q_raw hX U U' δ_U) _⦋0⦌) :
    let V : X _⦋0⦌ := ((pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) x).down
    let C_V := partAC hX V
    ∀ (wC : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V))
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U)))) _⦋0⦌),
      (pullback.fst (simplicialOvercategoryProjection
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U))) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V)))).app
        (op ⦋0⦌) wC =
        (partAresC_Q hX U U' δ_U).app (op ⦋0⦌)
          ((pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) x) →
      ∃ w1 : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V))
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌,
        (pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V)))).app
          (op ⦋0⦌) w1 =
          (partAres1_L hX U U' δ_U).app (op ⦋0⦌)
            ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
              ((partAev_QL_raw hX U U' δ_U).app (op ⦋0⦌) x)) ∧
        AreHomotopic (fiberVertexFunctor qcArrow.{u} C_V w1)
          (SSet.yonedaEquiv.symm δ_U.edge ≫ fiberVertexFunctor (partAC hX U) C_V wC) := by
  dsimp only
  let C_U := partAC hX U
  let Q := partAQ hX U U' δ_U
  let Q_L := partAQL hX U U' δ_U
  let q_Delta := edgePosetDiagram (A := qcArrow.{u}) (B := C_U) (SSet.yonedaEquiv.symm δ_U.edge)
  let res_QDelta : simplicialOvercategory Q ⟶ simplicialOvercategory q_Delta :=
    simplicialOvercategoryRestrict sqPosetInclDelta
      (sqDiagram_restrict_Delta (X := partAX_qc hX) (C_U := C_U) (partAp hX U) U' δ_U)
  have hQDelta_0 : res_QDelta ≫ simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2))
      (edgePosetDiagram_δ_zero (A := qcArrow.{u}) (B := C_U) (SSet.yonedaEquiv.symm δ_U.edge)) =
      partAres_QL hX U U' δ_U ≫ partAres1_L hX U U' δ_U := by
    have hL := simplicialOvercategoryRestrict_comp_local
      (p := Q) (q := q_Delta)
      (r := SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})))
      sqPosetInclDelta (sqDiagram_restrict_Delta (X := partAX_qc hX) (C_U := C_U) (partAp hX U) U' δ_U)
      (stdSimplex.δ (0 : Fin 2)) (edgePosetDiagram_δ_zero (A := qcArrow.{u}) (B := C_U) (SSet.yonedaEquiv.symm δ_U.edge))
      (SSet.const (nerveEquiv.symm sqBotLeft.{u + 2}) : (Δ[0] : SSet.{u + 2}) ⟶ _)
      (by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
        rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl)
      (by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply nerve.ext_of_isThin; funext i; fin_cases i; rfl)
    have hR := simplicialOvercategoryRestrict_comp_local
      (p := Q) (q := Q_L)
      (r := SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})))
      (nerveMap lPosetToSq.{u + 2}.monotone.functor) rfl
      (SSet.const (nerveEquiv.symm (lPosetOrderD.{u + 2} ⟨0⟩))) (partA_hL1 hX U U' δ_U)
      (SSet.const (nerveEquiv.symm sqBotLeft.{u + 2}) : (Δ[0] : SSet.{u + 2}) ⟶ _)
      (by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
        rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl)
      (by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply nerve.ext_of_isThin; funext i; fin_cases i; rfl)
    exact hL.trans hR.symm
  have hQDelta_1 : res_QDelta ≫ simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2))
      (edgePosetDiagram_δ_one (A := qcArrow.{u}) (B := C_U) (SSet.yonedaEquiv.symm δ_U.edge)) =
      partAresC_Q hX U U' δ_U :=
    simplicialOvercategoryRestrict_comp_local _ _ _ _ _ _ (by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply nerve.ext_of_isThin; funext i; fin_cases i; rfl)
  let V : X _⦋0⦌ := ((pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) x).down
  let C_V := partAC hX V
  intro wC hwC
  let zV : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V))
  let xQ := (pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) x
  have hxQ_proj : (simplicialOvercategoryProjection Q).app (op ⦋0⦌) xQ =
      coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V) := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (simplicialOvercategoryRestrict_projection (SSet.const (nerveEquiv.symm sqTopRight.{u + 2}))
        (partA_hQX hX U U' δ_U)) (op ⦋0⦌)) xQ
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (· ≫ simplicialOvercategoryProjection _)
        (pullback.condition (f := partAresX_Q hX U U' δ_U) (g := sliceOverXOp hX))) (op ⦋0⦌)) x
    exact h1.symm.trans (h2.trans (sliceOverXOp_vertex_edge hX V).1)
  let yD := res_QDelta.app (op ⦋0⦌) xQ
  have hyD_proj : (simplicialOvercategoryProjection q_Delta).app (op ⦋0⦌) yD =
      coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (simplicialOvercategoryRestrict_projection sqPosetInclDelta
        (sqDiagram_restrict_Delta (X := partAX_qc hX) (C_U := C_U) (partAp hX U) U' δ_U)) (op ⦋0⦌)) xQ).trans
      hxQ_proj
  let wD : (simplicialOvercategoryFiber q_Delta zV) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const yD) (𝟙 _)
      (by rw [SSet.const_comp, Category.id_comp, hyD_proj]))
  have hAre := areHomotopic_fiberVertexFunctor_of_edgeRestrict (A := qcArrow.{u}) (B := C_U) (Z := C_V)
    (SSet.yonedaEquiv.symm δ_U.edge) wD
  let w1 := (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
    (edgePosetDiagram_δ_zero (A := qcArrow.{u}) (B := C_U) (SSet.yonedaEquiv.symm δ_U.edge)) zV).app (op ⦋0⦌) wD
  let wC' := (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2))
    (edgePosetDiagram_δ_one (A := qcArrow.{u}) (B := C_U) (SSet.yonedaEquiv.symm δ_U.edge)) zV).app (op ⦋0⦌) wD
  have hwD_fst : (pullback.fst (simplicialOvercategoryProjection q_Delta) zV).app (op ⦋0⦌) wD = yD := by
    dsimp only [wD]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hw1_fst : (pullback.fst (simplicialOvercategoryProjection
      (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})) zV).app (op ⦋0⦌) w1 =
      (partAres1_L hX U U' δ_U).app (op ⦋0⦌)
        ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
          ((partAev_QL_raw hX U U' δ_U).app (op ⦋0⦌) x)) := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (simplicialOvercategoryFiberRestrict_fst (stdSimplex.δ (0 : Fin 2))
        (edgePosetDiagram_δ_zero (A := qcArrow.{u}) (B := C_U) (SSet.yonedaEquiv.symm δ_U.edge)) zV) (op ⦋0⦌)) wD
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hQDelta_0 (op ⦋0⦌)) xQ
    have hL3 : partAev_QL_raw hX U U' δ_U ≫ pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) =
        pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX) ≫ partAres_QL hX U U' δ_U :=
      pullback.lift_fst _ _ _
    have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app hL3 (op ⦋0⦌)) x
    exact h1.trans ((congrArg _ hwD_fst).trans (h2.trans (congrArg ((partAres1_L hX U U' δ_U).app (op ⦋0⦌)) h3.symm)))
  have hwC'_eq : wC' = wC := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (simplicialOvercategoryFiberRestrict_fst (stdSimplex.δ (1 : Fin 2))
        (edgePosetDiagram_δ_one (A := qcArrow.{u}) (B := C_U) (SSet.yonedaEquiv.symm δ_U.edge)) zV) (op ⦋0⦌)) wD
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hQDelta_1 (op ⦋0⦌)) xQ
    have hFstEq : (pullback.fst (simplicialOvercategoryProjection
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})) zV).app (op ⦋0⦌) wC' =
        (pullback.fst (simplicialOvercategoryProjection
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})) zV).app (op ⦋0⦌) wC :=
      h1.trans ((congrArg _ hwD_fst).trans (h2.trans hwC.symm))
    apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
    · apply SSet.yonedaEquiv.injective
      have hApp (u : (HigherToposTheory.rightMappingSpace
          (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V))
          (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌) :
          SSet.yonedaEquiv (SSet.yonedaEquiv.symm u ≫ pullback.fst _ zV) =
          (pullback.fst _ zV).app (op ⦋0⦌) u :=
        (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))
      exact (hApp wC').trans (hFstEq.trans (hApp wC).symm)
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  change AreHomotopic (fiberVertexFunctor qcArrow.{u} C_V w1)
    (SSet.yonedaEquiv.symm δ_U.edge ≫ fiberVertexFunctor C_U C_V wC') at hAre
  rw [hwC'_eq] at hAre
  exact ⟨w1, hw1_fst, hAre⟩

private theorem partA_hMapQL {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌} (ho_U : IsFinal (partAC hX U).1 o_U)
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U'))
    (x : (partAE_Q_raw hX U U' δ_U) _⦋0⦌) (hx : partAP_EQ hX U U' δ_U x) :
    partAP_EL hX U U' δ_U ((partAev_QL_raw hX U U' δ_U).app (op ⦋0⦌) x) := by
  have hSndL : (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
      ((partAev_QL_raw hX U U' δ_U).app (op ⦋0⦌) x) =
      (pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) x := by
    have hL : partAev_QL_raw hX U U' δ_U ≫ pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX) =
        pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX) :=
      pullback.lift_snd _ _ _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) x
  obtain ⟨wC, hwC_fst, hwC_inv⟩ := hx
  obtain ⟨w1, hw1_fst, hw1_hom⟩ := partA_hQDelta_homotopic hX U U' δ_U x wC hwC_fst
  let V := ((pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) x).down
  have : (partAC hX V).1.Quasicategory := (partAC hX V).2
  have hFin0 : IsFinal (partAC hX V).1
      ((SSet.yonedaEquiv.symm δ_U.edge ≫ fiberVertexFunctor (partAC hX U) (partAC hX V) wC).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) := by
    have h0 : (SSet.yonedaEquiv.symm δ_U.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = o_U := by
      have := (edge_map_src_tgt (𝟙 (partAC hX U).1) δ_U).1
      simpa only [Category.comp_id, NatTrans.id_app, types_id_apply] using this
    change IsFinal _ ((fiberVertexFunctor (partAC hX U) (partAC hX V) wC).app (op ⦋0⦌)
      ((SSet.yonedaEquiv.symm δ_U.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    rw [h0]
    exact hwC_inv.isFinal ho_U
  have hFin1 : IsFinal (partAC hX V).1
      ((fiberVertexFunctor qcArrow.{u} (partAC hX V) w1).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
    (isFinal_app_iff_of_areHomotopic hw1_hom (stdSimplex.obj₀Equiv.symm 0)).2 hFin0
  have hCong : ∀ (v₁ v₂ : (sliceBase X) _⦋0⦌), v₁ = v₂ →
      (∃ w : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down)))
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌,
        (pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down))))).app
          (op ⦋0⦌) w =
          (partAres1_L hX U U' δ_U).app (op ⦋0⦌)
            ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
              ((partAev_QL_raw hX U U' δ_U).app (op ⦋0⦌) x)) ∧
        IsFinal (partAC hX v₁.down).1
          ((fiberVertexFunctor qcArrow.{u} (partAC hX v₁.down) w).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) →
      (∃ w : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down)))
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌,
        (pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down))))).app
          (op ⦋0⦌) w =
          (partAres1_L hX U U' δ_U).app (op ⦋0⦌)
            ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
              ((partAev_QL_raw hX U U' δ_U).app (op ⦋0⦌) x)) ∧
        IsFinal (partAC hX v₂.down).1
          ((fiberVertexFunctor qcArrow.{u} (partAC hX v₂.down) w).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
    rintro _ _ rfl h; exact h
  exact hCong _ _ hSndL.symm ⟨w1, hw1_fst, hFin1⟩

private theorem partA_hRF_Q {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    rightFibrations ((componentSubcomplex (partAE_Q_raw hX U U' δ_U) (partAP_EQ hX U U' δ_U)).ι ≫
      pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)) := by
  have : Mono (SSet.const (nerveEquiv.symm sqTopRight.{u + 2}) :
      (Δ[0] : SSet.{u + 2}) ⟶ nerve SqPoset.{u + 2}) :=
    ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hRaw : IsRightFibration (pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)) :=
    (isRightFibration_iff_rightFibrations _).2 (rightFibrations.of_isPullback
      (IsPullback.of_hasPullback (partAresX_Q hX U U' δ_U) (sliceOverXOp hX))
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryRestrict _ (partA_hQX hX U U' δ_U))))
  refine (isRightFibration_iff_rightFibrations _).1 (isRightFibration_componentSubcomplex hRaw ?_)
  intro x y e hy
  obtain ⟨wy, hwy_fst, hwy_inv⟩ := hy
  have hB := partABackwardEdge hX (partAQ hX U U' δ_U) (partAC hX U)
    (SSet.const (nerveEquiv.symm sqTopRight.{u + 2})) (SSet.const (nerveEquiv.symm sqBot.{u + 2}))
    (partA_hQX hX U U' δ_U) (partA_hQC hX U U' δ_U) e
  dsimp only at hB
  rcases hB wy hwy_fst with ⟨wx, f, hwx_fst, hf_inv, hAre⟩
  exact ⟨wx, hwx_fst, (isInverseImageFunctor_iff_of_areHomotopic (partAC_isInfinityTopos hX U) hAre).2
    (hwy_inv.comp hf_inv)⟩

private theorem partA_hRF_L {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    rightFibrations ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι ≫
      pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)) := by
  have : Mono (SSet.const (nerveEquiv.symm (lPosetOrderU.{u + 2} ⟨0⟩)) :
      (Δ[0] : SSet.{u + 2}) ⟶ nerve LPoset.{u + 2}) :=
    ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hRaw : IsRightFibration (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)) :=
    (isRightFibration_iff_rightFibrations _).2 (rightFibrations.of_isPullback
      (IsPullback.of_hasPullback (partAresX_L hX U U' δ_U) (sliceOverXOp hX))
      ((isRightFibration_iff_rightFibrations _).1
        (isRightFibration_simplicialOvercategoryRestrict _ (partA_hLX hX U U' δ_U))))
  refine (isRightFibration_iff_rightFibrations _).1 (isRightFibration_componentSubcomplex hRaw ?_)
  intro x y e hy
  obtain ⟨wy, hwy_fst, hwy_fin⟩ := hy
  have hB := partABackwardEdge hX (partAQL hX U U' δ_U) qcArrow.{u}
    (SSet.const (nerveEquiv.symm (lPosetOrderU.{u + 2} ⟨0⟩)))
    (SSet.const (nerveEquiv.symm (lPosetOrderD.{u + 2} ⟨0⟩)))
    (partA_hLX hX U U' δ_U) (partA_hL1 hX U U' δ_U) e
  dsimp only at hB
  rcases hB wy hwy_fst with ⟨wx, f, hwx_fst, hf_inv, hAre⟩
  let C₁ := partAC hX ((pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) x).down
  let C₂ := partAC hX ((pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) y).down
  have : C₁.1.Quasicategory := C₁.2
  have : C₂.1.Quasicategory := C₂.2
  have hF1 : IsFinal C₁.1 ((fiberVertexFunctor qcArrow.{u} C₂ wy ≫ f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :=
    hf_inv.isFinal hwy_fin
  exact ⟨wx, hwx_fst, (isFinal_app_iff_of_areHomotopic hAre (stdSimplex.obj₀Equiv.symm 0)).2 hF1⟩

private abbrev partAev_QL {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌} (ho_U : IsFinal (partAC hX U).1 o_U)
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    (componentSubcomplex (partAE_Q_raw hX U U' δ_U) (partAP_EQ hX U U' δ_U) : SSet.{u + 2}) ⟶
      (componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U) : SSet.{u + 2}) :=
  componentSubcomplexMap (partAev_QL_raw hX U U' δ_U) (partA_hMapQL hX U U' ho_U δ_U)

private theorem partAev_QL_proj {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌} (ho_U : IsFinal (partAC hX U).1 o_U)
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) :
    partAev_QL hX U U' ho_U δ_U ≫
      (componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι ≫
      pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX) =
      (componentSubcomplex (partAE_Q_raw hX U U' δ_U) (partAP_EQ hX U U' δ_U)).ι ≫
      pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX) := by
  dsimp only [partAev_QL]
  rw [← Category.assoc, componentSubcomplexMap_ι, Category.assoc]
  exact congrArg ((componentSubcomplex (partAE_Q_raw hX U U' δ_U) (partAP_EQ hX U U' δ_U)).ι ≫ ·)
    (pullback.lift_snd _ _ _)

private abbrev partAzV {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (V : X _⦋0⦌) :
    (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
  SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX V)))

private def partAφV_raw {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (V : X _⦋0⦌) :
    (simplicialOvercategoryFiber (SSet.const (coherentNerveVertex
      (show ambientOppositeQuasicategories.{u + 1} from op (partAX_qc hX))) :
      (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) (partAzV hX V)) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift
    (SSet.const ((sliceOverXOp hX).app (op ⦋0⦌) (ULift.up.{u + 2, u + 1} V))) (𝟙 _)
    (by rw [SSet.const_comp, Category.id_comp]; exact congrArg SSet.const (sliceOverXOp_vertex_edge hX V).1))

private theorem partAφV_mem {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (V : X _⦋0⦌) :
    IsInverseImageFunctor (fiberVertexFunctor (partAX_qc hX) (partAC hX V) (partAφV_raw hX V)) := by
  let X_qc := partAX_qc hX
  let C_V := partAC hX V
  let w_V := (sliceOverXOp hX).app (op ⦋0⦌) (ULift.up.{u + 2, u + 1} V)
  have hVSpec := sliceOverXOp_vertex_edge hX V
  dsimp only at hVSpec
  rcases hVSpec with ⟨_, hEdgeV, hpV_inv⟩
  have hEqEdge : (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
      (simplicialOvercategoryFiberHomEquiv _ _ Δ[0] (SSet.yonedaEquiv.symm (partAφV_raw hX V))).val =
      overcategoryVertexEdgeMap w_V := by
    dsimp only [overcategoryVertexEdgeMap]; congr 1
    rw [simplicialOvercategoryVertexEquiv_apply_val]
    change (simplicialOvercategoryHomEquiv _ Δ[0]
      (SSet.yonedaEquiv.symm (partAφV_raw hX V) ≫ pullback.fst _ _)).val = _
    rw [SSet.yonedaEquiv_symm_comp]
    have hF : (pullback.fst _ (partAzV hX V)).app (op ⦋0⦌) (partAφV_raw hX V) = w_V := by
      dsimp only [partAφV_raw]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
    rw [hF]
  have hEqCat := (opIso_edge_eq_catInfinityEdgeOf (partAφV_raw hX V)).symm.trans
    ((congrArg (fun k ↦ (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
      SSet.opFunctor.map (k ≫ catInfinity.oppositeIso.{u + 1}.inv) ≫
      (SSet.opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom) (hEqEdge.trans hEdgeV)).trans
      (edgePosetDiagram_eq_opEdge _))
  have hFunEq := (catInfinity.edgeEquiv X_qc C_V).symm.injective (Subtype.ext hEqCat)
  exact hFunEq.symm ▸ hpV_inv

private def partAφV {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (V : X _⦋0⦌) :
    (componentSubcomplex (simplicialOvercategoryFiber (SSet.const (coherentNerveVertex
      (show ambientOppositeQuasicategories.{u + 1} from op (partAX_qc hX))) :
      (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) (partAzV hX V))
      (fun w ↦ IsInverseImageFunctor (fiberVertexFunctor (partAX_qc hX) (partAC hX V) w)) : SSet.{u + 2}) _⦋0⦌ :=
  ⟨partAφV_raw hX V, (mem_componentSubcomplex_iff).2 (fun i ↦ by
    have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 ⦋0⦌ := by ext k; fin_cases k; fin_cases i; rfl
    rw [hid, op_id]; simpa using partAφV_mem hX V)⟩

private abbrev partAres_QL_f {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) (V : X _⦋0⦌) :=
  simplicialOvercategoryFiberRestrict (p := partAQ hX U U' δ_U) (r := partAQL hX U U' δ_U)
    (nerveMap lPosetToSq.{u + 2}.monotone.functor) rfl (partAzV hX V)

private abbrev partAres_QX_f {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) (V : X _⦋0⦌) :=
  simplicialOvercategoryFiberRestrict (p := partAQ hX U U' δ_U)
    (SSet.const (nerveEquiv.symm sqTopRight.{u + 2}) : (Δ[0] : SSet.{u + 2}) ⟶ nerve SqPoset.{u + 2})
    (partA_hQX hX U U' δ_U) (partAzV hX V)

private abbrev partAres_LX_f {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) (V : X _⦋0⦌) :=
  simplicialOvercategoryFiberRestrict (p := partAQL hX U U' δ_U)
    (SSet.const (nerveEquiv.symm (lPosetOrderU.{u + 2} ⟨0⟩)) : (Δ[0] : SSet.{u + 2}) ⟶ nerve LPoset.{u + 2})
    (partA_hLX hX U U' δ_U) (partAzV hX V)

private abbrev partAres_QC_f {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) (V : X _⦋0⦌) :=
  simplicialOvercategoryFiberRestrict (p := partAQ hX U U' δ_U)
    (SSet.const (nerveEquiv.symm sqBot.{u + 2}) : (Δ[0] : SSet.{u + 2}) ⟶ nerve SqPoset.{u + 2})
    (partA_hQC hX U U' δ_U) (partAzV hX V)

private abbrev partAres_L1_f {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) (V : X _⦋0⦌) :=
  simplicialOvercategoryFiberRestrict (p := partAQL hX U U' δ_U)
    (SSet.const (nerveEquiv.symm (lPosetOrderD.{u + 2} ⟨0⟩)) : (Δ[0] : SSet.{u + 2}) ⟶ nerve LPoset.{u + 2})
    (partA_hL1 hX U U' δ_U) (partAzV hX V)

private abbrev partAP_Q_f {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) (V : X _⦋0⦌) :
    (simplicialOvercategoryFiber (partAQ hX U U' δ_U) (partAzV hX V)) _⦋0⦌ → Prop :=
  fun w ↦ IsInverseImageFunctor (fiberVertexFunctor (partAC hX U) (partAC hX V)
    ((partAres_QC_f hX U U' δ_U V).app (op ⦋0⦌) w))

private abbrev partAP_L_f {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) (V : X _⦋0⦌) :
    (simplicialOvercategoryFiber (partAQL hX U U' δ_U) (partAzV hX V)) _⦋0⦌ → Prop :=
  fun w ↦ IsInverseImageFunctor (fiberVertexFunctor (partAX_qc hX) (partAC hX V)
      ((partAres_LX_f hX U U' δ_U V).app (op ⦋0⦌) w)) ∧
    IsFinal (partAC hX V).1 ((fiberVertexFunctor qcArrow.{u} (partAC hX V)
      ((partAres_L1_f hX U U' δ_U V).app (op ⦋0⦌) w)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))

private abbrev partAP_X_f {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) (V : X _⦋0⦌) :
    (simplicialOvercategoryFiber (SSet.const (coherentNerveVertex
      (show ambientOppositeQuasicategories.{u + 1} from op (partAX_qc hX))) :
      (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) (partAzV hX V)) _⦋0⦌ → Prop :=
  fun w ↦ IsInverseImageFunctor (fiberVertexFunctor (partAX_qc hX) (partAC hX V) w)

set_option maxHeartbeats 400000 in
/-- First half of Step 3: invoke `fiberPsi_strictFiber_homotopyInverse` at `C_V` and `φV`. -/
private theorem partA_fiber_hHI_f {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) (hp_U : IsInverseImageFunctor (partAp hX U))
    (o_U : (partAC hX U).1 _⦋0⦌) (ho_U : IsFinal (partAC hX U).1 o_U)
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U'))
    (hClass : ∀ Z : LTopStrict.{u},
      categoricalEquivalences (lTopSectionEvaluation (X := LTopStrict.of hX)
        (A := LTopStrict.of (partAC_isInfinityTopos hX U)) hp_U δ_U ho_U Z))
    (V : X _⦋0⦌) :
    ∃ (hMapQL_f : ∀ w, partAP_Q_f hX U U' δ_U V w → partAP_L_f hX U U' δ_U V ((partAres_QL_f hX U U' δ_U V).app (op ⦋0⦌) w))
      (hMapQX_f : ∀ w, partAP_Q_f hX U U' δ_U V w → partAP_X_f hX V ((partAres_QX_f hX U U' δ_U V).app (op ⦋0⦌) w))
      (hMapLX_f : ∀ w, partAP_L_f hX U U' δ_U V w → partAP_X_f hX V ((partAres_LX_f hX U U' δ_U V).app (op ⦋0⦌) w))
      (hComm_f : componentSubcomplexMap (partAres_QL_f hX U U' δ_U V) hMapQL_f ≫
          componentSubcomplexMap (partAres_LX_f hX U U' δ_U V) hMapLX_f =
          componentSubcomplexMap (partAres_QX_f hX U U' δ_U V) hMapQX_f),
      HasSimplicialHomotopyInverse (vertexFiberMap
        (componentSubcomplexMap (partAres_QX_f hX U U' δ_U V) hMapQX_f)
        (componentSubcomplexMap (partAres_LX_f hX U U' δ_U V) hMapLX_f)
        (componentSubcomplexMap (partAres_QL_f hX U U' δ_U V) hMapQL_f)
        hComm_f (SSet.const (partAφV hX V))) := by
  have hC_U : IsInfinityTopos.{u, u + 1} (partAC hX U).1 := partAC_isInfinityTopos hX U
  have hC_V : IsInfinityTopos.{u, u + 1} (partAC hX V).1 := partAC_isInfinityTopos hX V
  have hPsi := fiberPsi_strictFiber_homotopyInverse (X := partAX_qc hX) (C_U := partAC hX U)
    hX hC_U hp_U U' ho_U δ_U (LTopStrict.of hC_V) (hClass (LTopStrict.of hC_V))
  dsimp only at hPsi
  rcases hPsi with ⟨hMapQL_f, hMapQX_f, hMapLX_f, _, hFibHI⟩
  have hMapQL_f' : ∀ w, partAP_Q_f hX U U' δ_U V w →
      partAP_L_f hX U U' δ_U V ((partAres_QL_f hX U U' δ_U V).app (op ⦋0⦌) w) := hMapQL_f
  have hMapQX_f' : ∀ w, partAP_Q_f hX U U' δ_U V w →
      partAP_X_f hX V ((partAres_QX_f hX U U' δ_U V).app (op ⦋0⦌) w) := hMapQX_f
  have hMapLX_f' : ∀ w, partAP_L_f hX U U' δ_U V w →
      partAP_X_f hX V ((partAres_LX_f hX U U' δ_U V).app (op ⦋0⦌) w) := hMapLX_f
  have hComm_f : componentSubcomplexMap (partAres_QL_f hX U U' δ_U V) hMapQL_f' ≫
      componentSubcomplexMap (partAres_LX_f hX U U' δ_U V) hMapLX_f' =
      componentSubcomplexMap (partAres_QX_f hX U U' δ_U V) hMapQX_f' := by
    apply (cancel_mono (componentSubcomplex _ (partAP_X_f hX V)).ι).1
    rw [Category.assoc, componentSubcomplexMap_ι, ← Category.assoc, componentSubcomplexMap_ι,
      Category.assoc, componentSubcomplexMap_ι]
    congr 1
    exact (simplicialOvercategoryFiberRestrict_comp _ _ _ _).trans
      (simplicialOvercategoryFiberRestrict_congr (by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply nerve.ext_of_isThin; funext i; fin_cases i; rfl) _ _)
  exact ⟨hMapQL_f', hMapQX_f', hMapLX_f', hComm_f, hFibHI hComm_f (partAφV hX V)⟩

private def partA_eRawQ {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) (V : X _⦋0⦌) :
    pullback (pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX))
        (SSet.const (ULift.up.{u + 2, u + 1} V) : (Δ[0] : SSet.{u + 2}) ⟶ _) ≅
      pullback (partAres_QX_f hX U U' δ_U V)
        (SSet.const (partAφV hX V).1 : (Δ[0] : SSet.{u + 2}) ⟶ _) :=
  pullbackSndFiberIso (partAresX_Q hX U U' δ_U) (sliceOverXOp hX) (ULift.up V) ≪≫
    overcategoryRestrictFiberIsoOfEq (p := partAQ hX U U' δ_U)
      (SSet.const (nerveEquiv.symm sqTopRight.{u + 2}) : (Δ[0] : SSet.{u + 2}) ⟶ nerve SqPoset.{u + 2})
      (partA_hQX hX U U' δ_U) ((sliceOverXOp hX).app (op ⦋0⦌) (ULift.up.{u + 2, u + 1} V))
      (sliceOverXOp_vertex_edge hX V).1

private def partA_eRawL {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) (V : X _⦋0⦌) :
    pullback (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX))
        (SSet.const (ULift.up.{u + 2, u + 1} V) : (Δ[0] : SSet.{u + 2}) ⟶ _) ≅
      pullback (partAres_LX_f hX U U' δ_U V)
        (SSet.const (partAφV hX V).1 : (Δ[0] : SSet.{u + 2}) ⟶ _) :=
  pullbackSndFiberIso (partAresX_L hX U U' δ_U) (sliceOverXOp hX) (ULift.up V) ≪≫
    overcategoryRestrictFiberIsoOfEq (p := partAQL hX U U' δ_U)
      (SSet.const (nerveEquiv.symm (lPosetOrderU.{u + 2} ⟨0⟩)) : (Δ[0] : SSet.{u + 2}) ⟶ nerve LPoset.{u + 2})
      (partA_hLX hX U U' δ_U) ((sliceOverXOp hX).app (op ⦋0⦌) (ULift.up.{u + 2, u + 1} V))
      (sliceOverXOp_vertex_edge hX V).1

private theorem partA_eRawQ_fst {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) (V : X _⦋0⦌) :
    (partA_eRawQ hX U U' δ_U V).hom ≫
      pullback.fst (partAres_QX_f hX U U' δ_U V) (SSet.const (partAφV hX V).1) ≫
      pullback.fst (simplicialOvercategoryProjection (partAQ hX U U' δ_U)) (partAzV hX V) =
      pullback.fst (pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX))
        (SSet.const (ULift.up.{u + 2, u + 1} V)) ≫
        pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX) :=
  (Category.assoc _ _ _).trans
    ((congrArg ((pullbackSndFiberIso (partAresX_Q hX U U' δ_U) (sliceOverXOp hX) (ULift.up V)).hom ≫ ·)
      (overcategoryRestrictFiberIsoOfEq_hom_fst (p := partAQ hX U U' δ_U)
        (SSet.const (nerveEquiv.symm sqTopRight.{u + 2}) : (Δ[0] : SSet.{u + 2}) ⟶ nerve SqPoset.{u + 2})
        (partA_hQX hX U U' δ_U) ((sliceOverXOp hX).app (op ⦋0⦌) (ULift.up.{u + 2, u + 1} V))
        (sliceOverXOp_vertex_edge hX V).1)).trans
      (IsPullback.isoPullback_hom_fst _))

private theorem partA_eRawL_fst {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) (V : X _⦋0⦌) :
    (partA_eRawL hX U U' δ_U V).hom ≫
      pullback.fst (partAres_LX_f hX U U' δ_U V) (SSet.const (partAφV hX V).1) ≫
      pullback.fst (simplicialOvercategoryProjection (partAQL hX U U' δ_U)) (partAzV hX V) =
      pullback.fst (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX))
        (SSet.const (ULift.up.{u + 2, u + 1} V)) ≫
        pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX) :=
  (Category.assoc _ _ _).trans
    ((congrArg ((pullbackSndFiberIso (partAresX_L hX U U' δ_U) (sliceOverXOp hX) (ULift.up V)).hom ≫ ·)
      (overcategoryRestrictFiberIsoOfEq_hom_fst (p := partAQL hX U U' δ_U)
        (SSet.const (nerveEquiv.symm (lPosetOrderU.{u + 2} ⟨0⟩)) : (Δ[0] : SSet.{u + 2}) ⟶ nerve LPoset.{u + 2})
        (partA_hLX hX U U' δ_U) ((sliceOverXOp hX).app (op ⦋0⦌) (ULift.up.{u + 2, u + 1} V))
        (sliceOverXOp_vertex_edge hX V).1)).trans
      (IsPullback.isoPullback_hom_fst _))

private theorem partA_hPQ_iff {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) (V : X _⦋0⦌)
    (x : (pullback (pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX))
      (SSet.const (ULift.up.{u + 2, u + 1} V))) _⦋0⦌) :
    partAP_EQ hX U U' δ_U
      ((pullback.fst (pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX))
        (SSet.const (ULift.up.{u + 2, u + 1} V))).app (op ⦋0⦌) x) ↔
      partAP_Q_f hX U U' δ_U V ((pullback.fst (partAres_QX_f hX U U' δ_U V) (SSet.const (partAφV hX V).1)).app
        (op ⦋0⦌) ((partA_eRawQ hX U U' δ_U V).hom.app (op ⦋0⦌) x)) := by
  let C_U := partAC hX U
  let C_V := partAC hX V
  let Q := partAQ hX U U' δ_U
  let zV := partAzV hX V
  let xQ := (pullback.fst (pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX))
    (SSet.const (ULift.up.{u + 2, u + 1} V))).app (op ⦋0⦌) x
  have hSndX : (pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) xQ =
      ULift.up.{u + 2, u + 1} V :=
    pullback_const_app_eq (pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)) (ULift.up V) x
  let wQ := (pullback.fst (partAres_QX_f hX U U' δ_U V) (SSet.const (partAφV hX V).1)).app (op ⦋0⦌)
    ((partA_eRawQ hX U U' δ_U V).hom.app (op ⦋0⦌) x)
  have hFstMatch : (pullback.fst (simplicialOvercategoryProjection Q) zV).app (op ⦋0⦌) wQ =
      (pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) xQ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (partA_eRawQ_fst hX U U' δ_U V) (op ⦋0⦌)) x
  have hC_match : (pullback.fst (simplicialOvercategoryProjection
      (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})) zV).app (op ⦋0⦌)
      ((partAres_QC_f hX U U' δ_U V).app (op ⦋0⦌) wQ) =
      (partAresC_Q hX U U' δ_U).app (op ⦋0⦌)
        ((pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) xQ) := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (simplicialOvercategoryFiberRestrict_fst (p := Q)
        (SSet.const (nerveEquiv.symm sqBot.{u + 2}) : (Δ[0] : SSet.{u + 2}) ⟶ nerve SqPoset.{u + 2})
        (partA_hQC hX U U' δ_U) zV) (op ⦋0⦌)) wQ
    exact h1.trans (congrArg ((partAresC_Q hX U U' δ_U).app (op ⦋0⦌)) hFstMatch)
  dsimp only [partAP_EQ, partAP_Q_f]
  have hCong : ∀ (v₁ v₂ : (sliceBase X) _⦋0⦌), v₁ = v₂ →
      ((∃ w : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down)))
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌,
        (pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down))))).app
          (op ⦋0⦌) w = (partAresC_Q hX U U' δ_U).app (op ⦋0⦌)
            ((pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) xQ) ∧
        IsInverseImageFunctor (fiberVertexFunctor C_U (partAC hX v₁.down) w)) ↔
      (∃ w : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down)))
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌,
        (pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down))))).app
          (op ⦋0⦌) w = (partAresC_Q hX U U' δ_U).app (op ⦋0⦌)
            ((pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) xQ) ∧
        IsInverseImageFunctor (fiberVertexFunctor C_U (partAC hX v₂.down) w))) := by
    rintro _ _ rfl; exact Iff.rfl
  refine (hCong _ _ hSndX).trans ?_
  constructor
  · rintro ⟨w', hw'fst, hw'inv⟩
    have hwEq : (partAres_QC_f hX U U' δ_U V).app (op ⦋0⦌) wQ = w' := by
      apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
      · apply SSet.yonedaEquiv.injective
        have hApp (u : (HigherToposTheory.rightMappingSpace
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V))
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌) :
            SSet.yonedaEquiv (SSet.yonedaEquiv.symm u ≫ pullback.fst _ zV) =
            (pullback.fst _ zV).app (op ⦋0⦌) u :=
          (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))
        exact (hApp _).trans (hC_match.trans (hw'fst.symm.trans (hApp _).symm))
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    exact hwEq.symm ▸ hw'inv
  · intro hInv; exact ⟨(partAres_QC_f hX U U' δ_U V).app (op ⦋0⦌) wQ, hC_match, hInv⟩

private theorem partA_hPL_iff {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) {o_U : (partAC hX U).1 _⦋0⦌}
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U')) (V : X _⦋0⦌)
    (x : (pullback (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX))
      (SSet.const (ULift.up.{u + 2, u + 1} V))) _⦋0⦌) :
    partAP_EL hX U U' δ_U
      ((pullback.fst (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX))
        (SSet.const (ULift.up.{u + 2, u + 1} V))).app (op ⦋0⦌) x) ↔
      partAP_L_f hX U U' δ_U V ((pullback.fst (partAres_LX_f hX U U' δ_U V) (SSet.const (partAφV hX V).1)).app
        (op ⦋0⦌) ((partA_eRawL hX U U' δ_U V).hom.app (op ⦋0⦌) x)) := by
  let C_V := partAC hX V
  let Q_L := partAQL hX U U' δ_U
  let zV := partAzV hX V
  let xL := (pullback.fst (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX))
    (SSet.const (ULift.up.{u + 2, u + 1} V))).app (op ⦋0⦌) x
  have hSndX : (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) xL =
      ULift.up.{u + 2, u + 1} V :=
    pullback_const_app_eq (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)) (ULift.up V) x
  let wL := (pullback.fst (partAres_LX_f hX U U' δ_U V) (SSet.const (partAφV hX V).1)).app (op ⦋0⦌)
    ((partA_eRawL hX U U' δ_U V).hom.app (op ⦋0⦌) x)
  have hFstMatch : (pullback.fst (simplicialOvercategoryProjection Q_L) zV).app (op ⦋0⦌) wL =
      (pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) xL :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (partA_eRawL_fst hX U U' δ_U V) (op ⦋0⦌)) x
  have h1_match : (pullback.fst (simplicialOvercategoryProjection
      (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})) zV).app (op ⦋0⦌)
      ((partAres_L1_f hX U U' δ_U V).app (op ⦋0⦌) wL) =
      (partAres1_L hX U U' δ_U).app (op ⦋0⦌)
        ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) xL) := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (simplicialOvercategoryFiberRestrict_fst (p := Q_L)
        (SSet.const (nerveEquiv.symm (lPosetOrderD.{u + 2} ⟨0⟩)) : (Δ[0] : SSet.{u + 2}) ⟶ nerve LPoset.{u + 2})
        (partA_hL1 hX U U' δ_U) zV) (op ⦋0⦌)) wL
    exact h1.trans (congrArg ((partAres1_L hX U U' δ_U).app (op ⦋0⦌)) hFstMatch)
  have hLX_eq : (partAres_LX_f hX U U' δ_U V).app (op ⦋0⦌) wL = (partAφV hX V).1 :=
    pullback_const_app_eq (partAres_LX_f hX U U' δ_U V) (partAφV hX V).1
      ((partA_eRawL hX U U' δ_U V).hom.app (op ⦋0⦌) x)
  dsimp only [partAP_EL, partAP_L_f]
  have hCong : ∀ (v₁ v₂ : (sliceBase X) _⦋0⦌), v₁ = v₂ →
      ((∃ w : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down)))
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌,
        (pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down))))).app
          (op ⦋0⦌) w = (partAres1_L hX U U' δ_U).app (op ⦋0⦌)
            ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) xL) ∧
        IsFinal (partAC hX v₁.down).1
          ((fiberVertexFunctor qcArrow.{u} (partAC hX v₁.down) w).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ↔
      (∃ w : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down)))
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌,
        (pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down))))).app
          (op ⦋0⦌) w = (partAres1_L hX U U' δ_U).app (op ⦋0⦌)
            ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) xL) ∧
        IsFinal (partAC hX v₂.down).1
          ((fiberVertexFunctor qcArrow.{u} (partAC hX v₂.down) w).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) := by
    rintro _ _ rfl; exact Iff.rfl
  refine (hCong _ _ hSndX).trans ?_
  constructor
  · rintro ⟨w', hw'fst, hw'fin⟩
    have hwEq : (partAres_L1_f hX U U' δ_U V).app (op ⦋0⦌) wL = w' := by
      apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
      · apply SSet.yonedaEquiv.injective
        have hApp (u : (HigherToposTheory.rightMappingSpace
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V))
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌) :
            SSet.yonedaEquiv (SSet.yonedaEquiv.symm u ≫ pullback.fst _ zV) =
            (pullback.fst _ zV).app (op ⦋0⦌) u :=
          (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))
        exact (hApp _).trans (h1_match.trans (hw'fst.symm.trans (hApp _).symm))
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    exact ⟨hLX_eq.symm ▸ partAφV_mem hX V, hwEq.symm ▸ hw'fin⟩
  · rintro ⟨_, hFin⟩; exact ⟨(partAres_L1_f hX U U' δ_U V).app (op ⦋0⦌) wL, h1_match, hFin⟩

/-- Step 3 of Part A: over every vertex `ULift.up V` of `sliceBase X`, the strict vertex fiber of
`partAev_QL` has a simplicial homotopy inverse. -/
private theorem partA_vertexFiber_homotopyInverse {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) (hp_U : IsInverseImageFunctor (partAp hX U))
    (o_U : (partAC hX U).1 _⦋0⦌) (ho_U : IsFinal (partAC hX U).1 o_U)
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U'))
    (hClass : ∀ Z : LTopStrict.{u},
      categoricalEquivalences (lTopSectionEvaluation (X := LTopStrict.of hX)
        (A := LTopStrict.of (partAC_isInfinityTopos hX U)) hp_U δ_U ho_U Z))
    (V : X _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (vertexFiberMap _ _ (partAev_QL hX U U' ho_U δ_U) (partAev_QL_proj hX U U' ho_U δ_U)
        (SSet.const (ULift.up.{u + 2, u + 1} V))) := by
  obtain ⟨_, _, _, _, hHI_f⟩ := partA_fiber_hHI_f hX U U' hp_U o_U ho_U δ_U hClass V
  exact partAFiberIsoSquare (partA_eRawQ hX U U' δ_U V) (partA_eRawL hX U U' δ_U V)
    (partA_hPQ_iff hX U U' δ_U V) (partA_hPL_iff hX U U' δ_U V)
    (pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX))
    (pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)) (partAres_QL hX U U' δ_U)
    (pullback.fst (simplicialOvercategoryProjection (partAQ hX U U' δ_U)) (partAzV hX V))
    (pullback.fst (simplicialOvercategoryProjection (partAQL hX U U' δ_U)) (partAzV hX V))
    (partAev_QL_raw_fst hX U U' δ_U)
    (simplicialOvercategoryFiberRestrict_fst (p := partAQ hX U U' δ_U) (r := partAQL hX U U' δ_U)
      (nerveMap lPosetToSq.{u + 2}.monotone.functor) rfl (partAzV hX V))
    (partA_eRawQ_fst hX U U' δ_U V) (partA_eRawL_fst hX U U' δ_U V)
    (fun a b hab ↦ pullback.hom_ext hab (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (partA_hRF_Q hX U U' δ_U) (partA_hRF_L hX U U' δ_U) hHI_f

set_option maxHeartbeats 500000 in
/-- **Global Part A reduction (HTT Remark 6.3.5.10).**
Given any object `U : X _⦋0⦌`, twisted object `U' : X _⦋0⦌`, final vertex `o_U` of `C_U`, and
edge `δ_U : o_U ⟶ p_U(U')` in `C_U` classifying sections of `U'`, the initiality of the canonical
identity vertex `e₀` of `E_U_LTop = pullback (LTop_{X/})_{u/} ← (sliceBase X)ᵒᵖ` reduces to the
finality of a vertex `f₀` of the right fibration `F_U_op ⟶ sliceBase X` lying over `ULift.up U`
whose `sqBotLeft` (`Δ[1]`) arrow in `C_U` is homotopic to `SSet.yonedaEquiv.symm δ_U.edge`. -/
private theorem partA_reduction {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (U U' : X _⦋0⦌) (hp_U : IsInverseImageFunctor (partAp hX U))
    (o_U : (partAC hX U).1 _⦋0⦌) (ho_U : IsFinal (partAC hX U).1 o_U)
    (δ_U : Edge o_U ((partAp hX U).app (op ⦋0⦌) U'))
    (hClass : ∀ Z : LTopStrict.{u},
      categoricalEquivalences (lTopSectionEvaluation (X := LTopStrict.of hX)
        (A := LTopStrict.of (partAC_isInfinityTopos hX U)) hp_U δ_U ho_U Z)) :
    let uLTop := (etaleSliceLTopEmbedding hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
    let E_U_LTop := pullback (simplicialUndercategoryProjection (SSet.const uLTop : (Δ[0] : SSet.{u + 2}) ⟶ _))
      (etaleSliceLTopEmbedding hX)
    let e₀LTop : E_U_LTop _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const (undercategoryIdVertex uLTop))
        (SSet.const (sliceBaseOpVertex U))
        (by rw [SSet.const_comp, SSet.const_comp, simplicialUndercategoryProjection_undercategoryIdVertex]))
    let F_U_op : SSet.{u + 2} := componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)
    ∃ f₀ : F_U_op _⦋0⦌,
      (IsFinal F_U_op f₀ → IsInitial E_U_LTop e₀LTop) ∧
      (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
        ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι.app (op ⦋0⦌) f₀) =
        ULift.up.{u + 2, u + 1} U ∧
      ∃ w₀ : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U)))
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌,
        (pullback.fst (simplicialOvercategoryProjection
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
            (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
          (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX U))))).app
          (op ⦋0⦌) w₀ =
          (partAres1_L hX U U' δ_U).app (op ⦋0⦌)
            ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
              ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι.app (op ⦋0⦌) f₀)) ∧
        AreHomotopic (fiberVertexFunctor qcArrow.{u} (partAC hX U) w₀) (SSet.yonedaEquiv.symm δ_U.edge) := by
  dsimp only
  let X_qc := partAX_qc hX
  let C_U := partAC hX U
  have := hX.quasicategory_ambient
  have := C_U.2
  have : (sliceBase X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : (sliceBase X).op.Quasicategory := quasicategory_op
  let q_P := edgePosetDiagram (A := X_qc) (B := C_U) (partAp hX U)
  let resX_P := simplicialOvercategoryRestrict (stdSimplex.δ (0 : Fin 2))
    (edgePosetDiagram_δ_zero (A := X_qc) (B := C_U) (partAp hX U))
  let resC_P := simplicialOvercategoryRestrict (stdSimplex.δ (1 : Fin 2))
    (edgePosetDiagram_δ_one (A := X_qc) (B := C_U) (partAp hX U))
  let res_QP : simplicialOvercategory (partAQ hX U U' δ_U) ⟶ simplicialOvercategory q_P :=
    simplicialOvercategoryRestrict sqPosetInclP
      (sqDiagram_restrict_P (X := X_qc) (C_U := C_U) (partAp hX U) U' δ_U)
  have hQP_X : res_QP ≫ resX_P = partAresX_Q hX U U' δ_U :=
    simplicialOvercategoryRestrict_comp_local _ _ _ _ _ _ (by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply nerve.ext_of_isThin; funext i; fin_cases i; rfl)
  have hQP_C : res_QP ≫ resC_P = partAresC_Q hX U U' δ_U :=
    simplicialOvercategoryRestrict_comp_local _ _ _ _ _ _ (by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply nerve.ext_of_isThin; funext i; fin_cases i; rfl)
  let E_P_raw := pullback resX_P (sliceOverXOp hX)
  let r_QP_raw : partAE_Q_raw hX U U' δ_U ⟶ E_P_raw :=
    pullback.lift (pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX) ≫ res_QP)
      (pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX))
      (by rw [Category.assoc, hQP_X, pullback.condition])
  let P_EP : E_P_raw _⦋0⦌ → Prop := fun x ↦
    let V : X _⦋0⦌ := ((pullback.snd resX_P (sliceOverXOp hX)).app (op ⦋0⦌) x).down
    let C_V := partAC hX V
    let yC := resC_P.app (op ⦋0⦌) ((pullback.fst resX_P (sliceOverXOp hX)).app (op ⦋0⦌) x)
    ∃ w : (HigherToposTheory.rightMappingSpace
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V))
      (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌,
      (pullback.fst (simplicialOvercategoryProjection
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_V)))).app
        (op ⦋0⦌) w = yC ∧
      IsInverseImageFunctor (fiberVertexFunctor C_U C_V w)
  have hFstP (z : (partAE_Q_raw hX U U' δ_U) _⦋0⦌) :
      resC_P.app (op ⦋0⦌) ((pullback.fst resX_P (sliceOverXOp hX)).app (op ⦋0⦌) (r_QP_raw.app (op ⦋0⦌) z)) =
      (partAresC_Q hX U U' δ_U).app (op ⦋0⦌)
        ((pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) z) := by
    have hL : r_QP_raw ≫ pullback.fst resX_P (sliceOverXOp hX) =
        pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX) ≫ res_QP :=
      pullback.lift_fst _ _ _
    exact (congrArg (resC_P.app (op ⦋0⦌)) (ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) z)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hQP_C (op ⦋0⦌))
        ((pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) z))
  have hSndP (z : (partAE_Q_raw hX U U' δ_U) _⦋0⦌) :
      (pullback.snd resX_P (sliceOverXOp hX)).app (op ⦋0⦌) (r_QP_raw.app (op ⦋0⦌) z) =
      (pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) z := by
    have hL : r_QP_raw ≫ pullback.snd resX_P (sliceOverXOp hX) =
        pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX) :=
      pullback.lift_snd _ _ _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) z
  have hPQ_iff_EP (z : (partAE_Q_raw hX U U' δ_U) _⦋0⦌) :
      partAP_EQ hX U U' δ_U z ↔ P_EP (r_QP_raw.app (op ⦋0⦌) z) := by
    dsimp only [partAP_EQ, P_EP]
    have hCong : ∀ (v₁ v₂ : (sliceBase X) _⦋0⦌) (y₁ y₂ : _), v₁ = v₂ → y₁ = y₂ →
        ((∃ w : (HigherToposTheory.rightMappingSpace
          (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down)))
          (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌,
          (pullback.fst (simplicialOvercategoryProjection
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
              (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down))))).app
            (op ⦋0⦌) w = y₁ ∧
          IsInverseImageFunctor (fiberVertexFunctor C_U (partAC hX v₁.down) w)) ↔
        (∃ w : (HigherToposTheory.rightMappingSpace
          (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down)))
          (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌,
          (pullback.fst (simplicialOvercategoryProjection
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
              (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down))))).app
            (op ⦋0⦌) w = y₂ ∧
          IsInverseImageFunctor (fiberVertexFunctor C_U (partAC hX v₂.down) w))) := by
      rintro _ _ _ _ rfl rfl; exact Iff.rfl
    exact hCong _ _ _ _ (hSndP z).symm (hFstP z).symm
  -- Step 1: `r_QP : Etilde_U_op ⟶ E_U_op` is a trivial Kan fibration!
  have hResQP_triv : trivialKanFibrations res_QP :=
    Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      sqPosetInclP ((isLeftAnodyne_iff_leftAnodyneExtensions _).1 isLeftAnodyne_sqPosetInclP) _
  have hPbQP : IsPullback (pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)) r_QP_raw
      res_QP (pullback.fst resX_P (sliceOverXOp hX)) := by
    refine ⟨⟨pullback.lift_fst _ _ _ |>.symm⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦
      pullback.lift s.fst (s.snd ≫ pullback.snd resX_P (sliceOverXOp hX)) (by
        rw [← hQP_X, ← Category.assoc, s.condition, Category.assoc, pullback.condition, ← Category.assoc]))
      (fun s ↦ pullback.lift_fst _ _ _)
      (fun s ↦ by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, s.condition]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd])
      (fun s m hm1 hm2 ↦ by
        apply pullback.hom_ext
        · rw [pullback.lift_fst]; exact hm1
        · rw [pullback.lift_snd, ← hm2, Category.assoc, pullback.lift_snd])⟩⟩
  have hR_QP_raw_triv : trivialKanFibrations r_QP_raw := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hResQP_triv ⊢
    exact (monomorphisms SSet.{u + 2}).rlp.of_isPullback hPbQP hResQP_triv
  let E_U_op : SSet.{u + 2} := componentSubcomplex E_P_raw P_EP
  let Etilde_U_op : SSet.{u + 2} := componentSubcomplex (partAE_Q_raw hX U U' δ_U) (partAP_EQ hX U U' δ_U)
  let F_U_op : SSet.{u + 2} := componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)
  let r_QP : Etilde_U_op ⟶ E_U_op := componentSubcomplexMap r_QP_raw (fun z hz ↦ (hPQ_iff_EP z).1 hz)
  have hR_QP_triv : trivialKanFibrations r_QP :=
    trivialKanFibrations_componentSubcomplexMap hR_QP_raw_triv hPQ_iff_EP
  -- Step 2: `partAev_QL : Etilde_U_op ⟶ F_U_op` is a categorical equivalence!
  have hRF_Q := partA_hRF_Q hX U U' δ_U
  have hRF_L := partA_hRF_L hX U U' δ_U
  have hEv_cat : categoricalEquivalences (partAev_QL hX U U' ho_U δ_U) := by
    let mOver : Over.mk ((componentSubcomplex (partAE_Q_raw hX U U' δ_U) (partAP_EQ hX U U' δ_U)).ι ≫
          pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)) ⟶
        Over.mk ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι ≫
          pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)) :=
      Over.homMk (partAev_QL hX U U' ho_U δ_U) (partAev_QL_proj hX U U' ho_U δ_U)
    have hPW : RightFibrationPointwiseEquivalence mOver := by
      intro b
      obtain ⟨v, rfl⟩ := SSet.yonedaEquiv.symm.surjective b
      rw [SSet.yonedaEquiv_symm_zero]
      rcases v with ⟨V⟩
      exact partA_vertexFiber_homotopyInverse hX U U' hp_U o_U ho_U δ_U hClass V
    exact ((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence mOver hRF_Q hRF_L).1 hPW).categoricalEquivalences
  -- Step 3: Obtain `e : E_U_LTop.op ≅ E_U_op`, lift `e₀_op` along `r_QP` to `e0t`, set `f₀ := partAev_QL(e0t)`!
  have hIsoE := exists_eULTopOpIso hX U
  dsimp only at hIsoE
  rcases hIsoE with ⟨e, he_snd, he_U, he_const⟩
  let uLTop := (etaleSliceLTopEmbedding hX).app (op ⦋0⦌) (sliceBaseOpVertex U)
  let E_U_LTop := pullback (simplicialUndercategoryProjection (SSet.const uLTop : (Δ[0] : SSet.{u + 2}) ⟶ _))
    (etaleSliceLTopEmbedding hX)
  let e₀LTop : E_U_LTop _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.const (undercategoryIdVertex uLTop))
      (SSet.const (sliceBaseOpVertex U))
      (by rw [SSet.const_comp, SSet.const_comp, simplicialUndercategoryProjection_undercategoryIdVertex]))
  let e₀_op : E_U_op _⦋0⦌ := e.hom.app (op ⦋0⦌) (opObjEquiv.symm e₀LTop)
  obtain ⟨e0t, he0t⟩ := exists_lift_vertex_of_trivialKanFibrations hR_QP_triv e₀_op
  let f₀ : F_U_op _⦋0⦌ := (partAev_QL hX U U' ho_U δ_U).app (op ⦋0⦌) e0t
  have : Etilde_U_op.Quasicategory := by
    have : InnerFibration ((componentSubcomplex (partAE_Q_raw hX U U' δ_U) (partAP_EQ hX U U' δ_U)).ι ≫
        pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)) :=
      (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hRF_Q)
    exact quasicategory_of_innerFibration
      ((componentSubcomplex (partAE_Q_raw hX U U' δ_U) (partAP_EQ hX U U' δ_U)).ι ≫
        pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX))
  have : F_U_op.Quasicategory := by
    have : InnerFibration ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι ≫
        pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)) :=
      (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hRF_L)
    exact quasicategory_of_innerFibration
      ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι ≫
        pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX))
  have : E_U_LTop.Quasicategory := by
    have : (simplicialUndercategory (SSet.const (lTopVertex (LTopStrict.of hX)) :
        (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}))).Quasicategory :=
      quasicategory_simplicialUndercategory _
    have hLF : leftFibrations (pullback.snd (simplicialUndercategoryProjection (SSet.const uLTop :
        (Δ[0] : SSet.{u + 2}) ⟶ _)) (etaleSliceLTopEmbedding hX)) :=
      leftFibrations.of_isPullback
        (IsPullback.of_hasPullback _ _)
        ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))
    have : InnerFibration (pullback.snd (simplicialUndercategoryProjection (SSet.const uLTop :
        (Δ[0] : SSet.{u + 2}) ⟶ _)) (etaleSliceLTopEmbedding hX)) :=
      (SSet.innerFibration_iff _).2 (leftFibrations_le_innerFibrations _ hLF)
    exact quasicategory_of_innerFibration
      (pullback.snd (simplicialUndercategoryProjection (SSet.const uLTop :
        (Δ[0] : SSet.{u + 2}) ⟶ _)) (etaleSliceLTopEmbedding hX))
  have : E_U_LTop.op.Quasicategory := quasicategory_op
  have : E_U_op.Quasicategory := quasicategory_of_iso e.symm
  have hR_QP_cat : categoricalEquivalences r_QP :=
    categoricalEquivalence_of_rlp_monomorphisms
      (by rwa [← trivialKanFibrations_eq_rlp_monomorphisms])
  let x₀ := (componentSubcomplex (partAE_Q_raw hX U U' δ_U) (partAP_EQ hX U U' δ_U)).ι.app (op ⦋0⦌) e0t
  have hRP_x₀ : r_QP_raw.app (op ⦋0⦌) x₀ = (componentSubcomplex E_P_raw P_EP).ι.app (op ⦋0⦌) e₀_op :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (componentSubcomplexMap_ι r_QP_raw (fun z hz ↦ (hPQ_iff_EP z).1 hz)) (op ⦋0⦌)) e0t).symm.trans
      (congrArg ((componentSubcomplex E_P_raw P_EP).ι.app (op ⦋0⦌)) he0t)
  have hEv_x₀ : (partAev_QL_raw hX U U' δ_U).app (op ⦋0⦌) x₀ =
      (componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι.app (op ⦋0⦌) f₀ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (componentSubcomplexMap_ι (partAev_QL_raw hX U U' δ_U) (partA_hMapQL hX U U' ho_U δ_U)) (op ⦋0⦌)) e0t).symm
  have he0t_U : (pullback.snd (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) x₀ =
      ULift.up.{u + 2, u + 1} U :=
    (hSndP x₀).symm.trans ((congrArg ((pullback.snd resX_P (sliceOverXOp hX)).app (op ⦋0⦌)) hRP_x₀).trans he_U)
  have hf₀_U : (pullback.snd (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
      ((componentSubcomplex (partAE_L_raw hX U U' δ_U) (partAP_EL hX U U' δ_U)).ι.app (op ⦋0⦌) f₀) =
      ULift.up.{u + 2, u + 1} U :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (partAev_QL_proj hX U U' ho_U δ_U) (op ⦋0⦌)) e0t).trans he0t_U
  refine ⟨f₀, fun hf₀_fin ↦ ?_, hf₀_U, ?_⟩
  · have he0t_fin : IsFinal Etilde_U_op e0t :=
      (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hEv_cat e0t).2 hf₀_fin
    have he₀_op_fin : IsFinal E_U_op e₀_op :=
      he0t ▸ (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hR_QP_cat e0t).1 he0t_fin
    have he₀_fin : IsFinal E_U_LTop.op (opObjEquiv.symm e₀LTop) := by
      have h := IsFinal.map_iso he₀_op_fin e.symm
      have hEq := ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) (opObjEquiv.symm e₀LTop)
      exact hEq ▸ h
    exact (isInitial_iff_isFinal_op e₀LTop).2 he₀_fin
  · let yC₀ := (partAresC_Q hX U U' δ_U).app (op ⦋0⦌)
      ((pullback.fst (partAresX_Q hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌) x₀)
    have hyC₀_eq : yC₀ = resC_P.app (op ⦋0⦌) ((pullback.fst resX_P (sliceOverXOp hX)).app (op ⦋0⦌)
        ((componentSubcomplex E_P_raw P_EP).ι.app (op ⦋0⦌) e₀_op)) :=
      (hFstP x₀).symm.trans (congrArg (fun z ↦ resC_P.app (op ⦋0⦌)
        ((pullback.fst resX_P (sliceOverXOp hX)).app (op ⦋0⦌) z)) hRP_x₀)
    have hyC₀_edge : overcategoryVertexEdgeMap yC₀ =
        SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) := by
      rw [hyC₀_eq]; exact he_const
    have hyC₀_proj : (simplicialOvercategoryProjection _).app (op ⦋0⦌) yC₀ =
        coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U) := by
      rw [hyC₀_eq]
      have h1 : resC_P ≫ simplicialOvercategoryProjection _ = resX_P ≫ simplicialOvercategoryProjection _ := by
        rw [simplicialOvercategoryRestrict_projection, simplicialOvercategoryRestrict_projection]
      have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌))
        ((pullback.fst resX_P (sliceOverXOp hX)).app (op ⦋0⦌) ((componentSubcomplex E_P_raw P_EP).ι.app (op ⦋0⦌) e₀_op))
      have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (· ≫ simplicialOvercategoryProjection _) (pullback.condition (f := resX_P) (g := sliceOverXOp hX)))
        (op ⦋0⦌)) ((componentSubcomplex E_P_raw P_EP).ι.app (op ⦋0⦌) e₀_op)
      refine h2.trans (h3.trans ?_)
      exact (congrArg (fun v ↦ (simplicialOvercategoryProjection _).app (op ⦋0⦌)
        ((sliceOverXOp hX).app (op ⦋0⦌) v)) he_U).trans (sliceOverXOp_vertex_edge hX U).1
    let wC₀ : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const yC₀) (𝟙 _)
        (by rw [SSet.const_comp, Category.id_comp, hyC₀_proj]))
    have hwC₀_fst : (pullback.fst (simplicialOvercategoryProjection
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
          (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)))).app
        (op ⦋0⦌) wC₀ = yC₀ := by
      dsimp only [wC₀]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
    have hwC₀_id : fiberVertexFunctor C_U C_U wC₀ = 𝟙 C_U.1 :=
      fiberVertexFunctor_of_const_edge C_U wC₀ (by rw [hwC₀_fst]; exact hyC₀_edge)
    have hQuad := partA_hQDelta_homotopic hX U U' δ_U x₀
    dsimp only at hQuad
    have hQuadCong : ∀ (v₁ v₂ : (sliceBase X) _⦋0⦌), v₁ = v₂ →
        (∀ (wC : (HigherToposTheory.rightMappingSpace
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down)))
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌),
          (pullback.fst (simplicialOvercategoryProjection
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
              (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down))))).app
            (op ⦋0⦌) wC = yC₀ →
          ∃ w1 : (HigherToposTheory.rightMappingSpace
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down)))
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌,
            (pullback.fst (simplicialOvercategoryProjection
              (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
                (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
              (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₁.down))))).app
              (op ⦋0⦌) w1 =
              (partAres1_L hX U U' δ_U).app (op ⦋0⦌)
                ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
                  ((partAev_QL_raw hX U U' δ_U).app (op ⦋0⦌) x₀)) ∧
            AreHomotopic (fiberVertexFunctor qcArrow.{u} (partAC hX v₁.down) w1)
              (SSet.yonedaEquiv.symm δ_U.edge ≫ fiberVertexFunctor C_U (partAC hX v₁.down) wC)) →
        (∀ (wC : (HigherToposTheory.rightMappingSpace
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down)))
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U))) _⦋0⦌),
          (pullback.fst (simplicialOvercategoryProjection
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C_U)) :
              (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
            (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down))))).app
            (op ⦋0⦌) wC = yC₀ →
          ∃ w1 : (HigherToposTheory.rightMappingSpace
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down)))
            (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u}))) _⦋0⦌,
            (pullback.fst (simplicialOvercategoryProjection
              (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op qcArrow.{u})) :
                (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))
              (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op (partAC hX v₂.down))))).app
              (op ⦋0⦌) w1 =
              (partAres1_L hX U U' δ_U).app (op ⦋0⦌)
                ((pullback.fst (partAresX_L hX U U' δ_U) (sliceOverXOp hX)).app (op ⦋0⦌)
                  ((partAev_QL_raw hX U U' δ_U).app (op ⦋0⦌) x₀)) ∧
            AreHomotopic (fiberVertexFunctor qcArrow.{u} (partAC hX v₂.down) w1)
              (SSet.yonedaEquiv.symm δ_U.edge ≫ fiberVertexFunctor C_U (partAC hX v₂.down) wC)) := by
      rintro _ _ rfl h; exact h
    obtain ⟨w₀, hw₀_fst, hw₀_hom⟩ := hQuadCong _ _ he0t_U hQuad wC₀ hwC₀_fst
    rw [hEv_x₀] at hw₀_fst
    rw [hwC₀_id, Category.comp_id] at hw₀_hom
    exact ⟨w₀, hw₀_fst, hw₀_hom⟩

end PartAReduction

end

end HigherToposTheory.EtaleSliceFullFaithfulness
