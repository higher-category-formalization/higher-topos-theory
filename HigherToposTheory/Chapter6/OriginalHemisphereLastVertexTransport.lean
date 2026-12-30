module

import all HigherToposTheory.Chapter6.OriginalStrictHemisphereChartProvider
import all HigherToposTheory.Chapter6.OriginalHemisphere.CommonTriangleTetrahedra
import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictHemisphereIdentityProbe
import LeanFormalizations.Quasicategories.ArrowHomotopySmothering
import LeanFormalizations.Quasicategories.RightFibrationEdgeInverses

/-!
# Transport in the original slice for HTT Remark 6.5.1.5

Read the two comparison tetrahedra in the slice over the original third
object. The common face is retained as one edge of that slice.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

set_option backward.isDefEq.respectTransparency false

private theorem tetrahedronJoin_face (i : Fin 3) :
    simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      (HigherToposTheory.simplicialJoinStdIso 2 0).hom =
        (HigherToposTheory.simplicialJoinStdIso 1 0).hom ≫ stdSimplex.δ i.castSucc := by
  have h := HigherToposTheory.simplicialJoinStdIso_naturality.{u}
    (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at h
  refine h.trans (congrArg _ ?_)
  rw [CosimplicialObject.δ]
  congr 1
  ext j : 3
  fin_cases i <;> fin_cases j <;> rfl

private theorem tetrahedronJoin_inr :
    simplicialJoinInr (Δ[2] : SSet.{u}) Δ[0] ≫
      (HigherToposTheory.simplicialJoinStdIso 2 0).hom =
        (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)) ≫ stdSimplex.δ (0 : Fin 4) := by
  rw [HigherToposTheory.simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro j
  fin_cases j
  rfl

/-- The three faces of a tetrahedron containing its terminal vertex give
an actual composition simplex in the slice over that vertex. -/
theorem exists_sliceComposition_of_tetrahedron
    {C : SSet.{u}} {a b c d : C _⦋0⦌}
    {f : Edge a b} {g : Edge b c} {h : Edge a c}
    {r : Edge a d} {s : Edge b d} {t : Edge c d}
    (F : Edge.CompStruct f s r) (G : Edge.CompStruct g t s) (H : Edge.CompStruct h t r)
    (T : (Δ[3] : SSet.{u}) ⟶ C)
    (h₀ : stdSimplex.δ (0 : Fin 4) ≫ T = SSet.yonedaEquiv.symm G.simplex)
    (h₁ : stdSimplex.δ (1 : Fin 4) ≫ T = SSet.yonedaEquiv.symm H.simplex)
    (h₂ : stdSimplex.δ (2 : Fin 4) ≫ T = SSet.yonedaEquiv.symm F.simplex) :
    Nonempty (Edge.CompStruct (triangleEdgeInSlice F) (triangleEdgeInSlice G)
      (triangleEdgeInSlice H)) := by
  let P := pointClass d
  let A := (HigherToposTheory.simplicialJoinStdIso 2 0).hom ≫ T
  have hA : simplicialJoinInr (Δ[2] : SSet.{u}) Δ[0] ≫ A = P := by
    dsimp only [A]
    rw [← Category.assoc, tetrahedronJoin_inr, Category.assoc, h₀, Category.assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, G.d₀]
    exact edgeSimplex_target t
  let W := (simplicialOvercategoryHomEquiv P (Δ[2] : SSet.{u})).symm ⟨A, hA⟩
  have hface (i : Fin 3) {a' b' : C _⦋0⦌} {k : Edge a' b'}
      {l : Edge b' d} {m : Edge a' d} (S : Edge.CompStruct k l m)
      (hi : stdSimplex.δ i.castSucc ≫ T = SSet.yonedaEquiv.symm S.simplex) :
      (simplicialOvercategory P).δ i (SSet.yonedaEquiv W) = (triangleEdgeInSlice S).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply congrArg SSet.yonedaEquiv
    apply (simplicialOvercategoryHomEquiv P _).injective
    apply Subtype.ext
    change (simplicialOvercategoryHomEquiv P _ (stdSimplex.δ i ≫ W)).val =
      (simplicialOvercategoryHomEquiv P _ (triangleSliceMap S)).val
    rw [simplicialOvercategoryHomEquiv_naturality]
    dsimp only [W]
    rw [Equiv.apply_symm_apply,
      triangleSliceMap, Equiv.apply_symm_apply]
    change simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ A = _
    dsimp only [A]
    rw [← Category.assoc, tetrahedronJoin_face, Category.assoc, hi]
  exact ⟨⟨SSet.yonedaEquiv W, hface 2 F h₂, hface 0 G h₀, hface 1 H h₁⟩⟩

section CommonTriangle

open BifibrantSliceNerve KanAmbientComparison

local instance (priority := 2000) : EnrichedOrdinaryCategory (SSet.{u}) (SSet.{u}) :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

/-- Both comparison tetrahedra induce slice triangles with the same
specified diagonal. The other outer sides are the original and the strict
composing simplices viewed in the slice over the original third object. -/
theorem CommonKanTriangle.exists_sliceComparisons {x y z : spaces.{u} _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) :
    let q := (ambientEdge R.q).ofEq rfl R.target
    let pq := (ambientEdge (R.p ≫ R.q)).ofEq rfl R.target
    ∃ (s : Edge.CompStruct (ambientEdge R.p) q pq)
      (k : Edge.CompStruct R.k q h) (c : Edge.CompStruct R.jX pq h),
      Nonempty (Edge.CompStruct (triangleEdgeInSlice σ) (triangleEdgeInSlice R.right)
        (triangleEdgeInSlice k)) ∧
      Nonempty (Edge.CompStruct (triangleEdgeInSlice c) (triangleEdgeInSlice s)
        (triangleEdgeInSlice k)) := by
  obtain ⟨s, k, c, T, T', h₀, h₁, h₂, _, h₀', h₁', h₂', _⟩ := R.exists_coherentComparison σ
  exact ⟨s, k, c, exists_sliceComposition_of_tetrahedron σ R.right k T h₀ h₁ h₂,
    exists_sliceComposition_of_tetrahedron c s k T' h₀' h₁' h₂'⟩

end CommonTriangle

private abbrev pt := (Δ[0] : SSet.{u})
private abbrev interval := SSet.coherentIso.{u}

private abbrev transportEnd (X : SSet.{u}) (v : interval _⦋0⦌) : X ⟶ X ⊗ interval :=
  lift (𝟙 X) (SSet.const v)

@[reassoc]
private theorem transportEnd_natural {X Y : SSet.{u}} (f : X ⟶ Y) (v : interval _⦋0⦌) :
    transportEnd X v ≫ (f ▷ interval) = f ≫ transportEnd Y v := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [transportEnd, SSet.comp_const]

/-- Extend a coherent transport of the diagram and of a specified subcone
from the supplied fat cone. The two moving restrictions are prescribed on
all simplices, including their common base. -/
theorem exists_fatConeTransport {C A K : SSet.{u}} [C.Quasicategory]
    (j : A ⟶ K) [Mono j] (cone : fatJoin pt K ⟶ C)
    (diagram : K ⊗ interval ⟶ C) (subcone : fatJoin pt A ⊗ interval ⟶ C)
    (hd : transportEnd K SSet.coherentIso.x₀ ≫ diagram = fatJoinInr pt K ≫ cone)
    (hs : transportEnd (fatJoin pt A) SSet.coherentIso.x₀ ≫ subcone = fatJoin.map (𝟙 pt) j ≫ cone)
    (h : (fatJoinInr pt A ▷ interval) ≫ subcone = (j ▷ interval) ≫ diagram) :
    ∃ H : fatJoin pt K ⊗ interval ⟶ C,
      transportEnd (fatJoin pt K) SSet.coherentIso.x₀ ≫ H = cone ∧
      (fatJoinInr pt K ▷ interval) ≫ H = diagram ∧
      (fatJoin.map (𝟙 pt) j ▷ interval) ≫ H = subcone := by
  let E : SSet.{u} := ⊥_ SSet.{u}
  let k : E ⟶ pt := initial.to _
  let a := fatJoin.map k (𝟙 A)
  let b := fatJoin.map (𝟙 E) j
  let W := pushout a b
  let w : W ⟶ fatJoin pt K := fatJoinPushoutMap k j
  let : IsIso (fatJoinInr E A) := isIso_fatJoinInr_of_isInitial (E := E) initialIsInitial A
  let : IsIso (fatJoinInr E K) := isIso_fatJoinInr_of_isInitial (E := E) initialIsInitial K
  let : Mono k := by
    dsimp only [k, E]
    infer_instance
  let : Mono w := mono_fatJoinPushoutMap k j
  let eK : K ≅ fatJoin E K := asIso (fatJoinInr E K)
  let d := (eK.inv ▷ interval) ≫ diagram
  have hglue : (a ▷ interval) ≫ subcone = (b ▷ interval) ≫ d := by
    have h₁ : fatJoinInr E A ≫ a = fatJoinInr pt A := by simp [a, fatJoin.inr_map]
    have h₂ : (fatJoinInr E A ≫ b) ≫ eK.inv = j := by
      rw [show fatJoinInr E A ≫ b = j ≫ fatJoinInr E K from fatJoin.inr_map _ _,
        Category.assoc, show fatJoinInr E K ≫ eK.inv = 𝟙 K from eK.hom_inv_id, Category.comp_id]
    apply (cancel_epi (fatJoinInr E A ▷ interval)).1
    rw [← comp_whiskerRight_assoc, h₁, h, ← comp_whiskerRight_assoc]
    dsimp only [d]
    rw [← comp_whiskerRight_assoc, h₂]
  let Q : IsPushout (a ▷ interval) (b ▷ interval)
      (pushout.inl a b ▷ interval) (pushout.inr a b ▷ interval) :=
    (tensorRight interval).map_isPushout (IsPushout.of_hasPushout a b)
  let D := Q.desc subcone d hglue
  let X := fatJoin pt K
  have h₁ : pushout.inl a b ≫ w = fatJoin.map (𝟙 pt) j := pushout.inl_desc _ _ _
  have h₂ : pushout.inr a b ≫ w = fatJoin.map k (𝟙 K) := pushout.inr_desc _ _ _
  let t : pt ⟶ interval := SSet.const SSet.coherentIso.x₀
  let : Mono t := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have ht : categoricalEquivalences t := by
    change categoricalEquivalences (SSet.const SSet.coherentIso.x₀ : pt ⟶ interval)
    rw [← SSet.coherentIso.sourceInclusion_eq_const]
    exact SSet.coherentIso.categoricalEquivalence_sourceInclusion
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) w t
  have end_tensor (M : SSet.{u}) : M ◁ t = fst M pt ≫ transportEnd M SSet.coherentIso.x₀ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [t, SSet.comp_const]
  have hd' : transportEnd (fatJoin E K) SSet.coherentIso.x₀ ≫ d = fatJoin.map k (𝟙 K) ≫ cone := by
    dsimp only [d]
    rw [transportEnd_natural_assoc, hd, ← Category.assoc]
    congr 1
    apply (cancel_epi (fatJoinInr E K)).1
    change eK.hom ≫ eK.inv ≫ fatJoinInr pt K = _
    rw [eK.hom_inv_id_assoc, fatJoin.inr_map, Category.id_comp]
  have htop : (w ▷ pt) ≫ fst X pt ≫ cone = (W ◁ t) ≫ D := by
    let Q₀ : IsPushout (a ▷ pt) (b ▷ pt) (pushout.inl a b ▷ pt) (pushout.inr a b ▷ pt) :=
      (tensorRight pt).map_isPushout (IsPushout.of_hasPushout a b)
    apply Q₀.hom_ext
    · rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, ← Category.assoc _ w, h₁,
        ← whisker_exchange_assoc, Q.inl_desc, end_tensor, Category.assoc, hs]
    · rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, ← Category.assoc _ w, h₂,
        ← whisker_exchange_assoc, Q.inr_desc, end_tensor, Category.assoc, hd']
  let sq : CommSq (P.isPushout.desc (fst X pt ≫ cone) D htop) P.ι
      (terminal.from C) (terminal.from (X ⊗ interval)) := ⟨terminalIsTerminal.hom_ext _ _⟩
  let : sq.HasLift := (((quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance)
    P.ι (categoricalAnodyneExtensions_pushoutObjObjι P (Or.inr ht))).sq_hasLift sq
  have p₁ : P.inl ≫ P.ι = X ◁ t := P.inl_ι
  have p₂ : P.inr ≫ P.ι = w ▷ interval := P.inr_ι
  have hl : (X ◁ t) ≫ sq.lift = fst X pt ≫ cone := by
    rw [← p₁, Category.assoc, sq.fac_left, IsPushout.inl_desc]
  have hr : (w ▷ interval) ≫ sq.lift = D := by
    rw [← p₂, Category.assoc, sq.fac_left, IsPushout.inr_desc]
  refine ⟨sq.lift, ?_, ?_, ?_⟩
  · let s := lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X)
    have he : s ≫ (X ◁ t) = transportEnd X SSet.coherentIso.x₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [s, t, SSet.comp_const]
    rw [← he, Category.assoc, hl, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  · have hh : (eK.hom ≫ pushout.inr a b) ≫ w = fatJoinInr pt K := by
      rw [Category.assoc, h₂]
      exact (fatJoin.inr_map k (𝟙 K)).trans (Category.id_comp _)
    rw [← hh, comp_whiskerRight_assoc, hr, comp_whiskerRight_assoc, IsPushout.inr_desc Q]
    change (eK.hom ▷ interval) ≫ (eK.inv ▷ interval) ≫ diagram = diagram
    rw [← comp_whiskerRight_assoc, eK.hom_inv_id, id_whiskerRight, Category.id_comp]
  · rw [← h₁, comp_whiskerRight_assoc, hr, IsPushout.inl_desc Q]

private abbrev edge := (Δ[1] : SSet.{u})

private theorem exists_edgeTransport_of_compositions
    {C : SSet.{u}} [C.Quasicategory] {a b c d : C _⦋0⦌}
    {e₀ : Edge a b} {e₁ : Edge d c} {k : Edge a c} {r : Edge b c} {l : Edge a d}
    (F : Edge.CompStruct e₀ r k) (G : Edge.CompStruct l e₁ k)
    (hr : IsIso (HomotopyCategory.homMk r)) (hl : IsIso (HomotopyCategory.homMk l)) :
    ∃ W : edge ⊗ interval ⟶ C,
      transportEnd edge SSet.coherentIso.x₀ ≫ W = SSet.yonedaEquiv.symm e₁.edge ∧
      transportEnd edge SSet.coherentIso.x₁ ≫ W = SSet.yonedaEquiv.symm e₀.edge := by
  let Q := ArrowHomotopyComparison.comparison C
  let : Q.Full := (ArrowHomotopyComparison.comparison_isSmothering C).full
  let : Q.ReflectsIsomorphisms := ArrowHomotopyComparison.comparison_reflectsIsomorphisms C
  have hobj {x y : C _⦋0⦌} (e : Edge x y) :
      Q.obj (HomotopyCategory.mk (functionSpaceVertexEquiv edge C (SSet.yonedaEquiv.symm e.edge))) =
        Arrow.mk (HomotopyCategory.homMk e) := by
    rw [ArrowHomotopyComparison.comparison_obj_mk]
    apply ArrowHomotopyComparison.arrow_mk_homMk_eq_of_edge_eq
    rw [ArrowHomotopyComparison.evaluatedEdge_edge_uncurry]
    change SSet.yonedaEquiv ((functionSpaceVertexEquiv edge C).symm
      (functionSpaceVertexEquiv edge C (SSet.yonedaEquiv.symm e.edge))) = e.edge
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  let i : Arrow.mk (HomotopyCategory.homMk e₀) ≅ Arrow.mk (HomotopyCategory.homMk k) :=
    Arrow.isoMk (Iso.refl _) (asIso (HomotopyCategory.homMk r)) (by
      change 𝟙 _ ≫ HomotopyCategory.homMk k = HomotopyCategory.homMk e₀ ≫ HomotopyCategory.homMk r
      rw [Category.id_comp]
      exact (HomotopyCategory.homMk_comp_homMk F).symm)
  let j : Arrow.mk (HomotopyCategory.homMk k) ≅ Arrow.mk (HomotopyCategory.homMk e₁) :=
    Arrow.isoMk (asIso (HomotopyCategory.homMk l)) (Iso.refl _) (by
      change HomotopyCategory.homMk l ≫ HomotopyCategory.homMk e₁ = HomotopyCategory.homMk k ≫ 𝟙 _
      rw [Category.comp_id]
      exact HomotopyCategory.homMk_comp_homMk G)
  let m := eqToIso (hobj e₀) ≪≫ i ≪≫ j ≪≫ eqToIso (hobj e₁).symm
  let v := Q.preimage m.hom
  have hm : IsIso (Q.map v) := by rw [Functor.map_preimage]; infer_instance
  let : IsIso v := isIso_of_reflects_iso v Q
  exact exists_coherentCylinder_of_functionSpaceIsoClass_eq (Quotient.sound ⟨(asIso v).symm⟩)

private theorem sliceTriangleSide_isIso
    {C : SSet.{u}} [C.Quasicategory] {a b c : C _⦋0⦌}
    {p : Edge a b} {q : Edge b c} {pq : Edge a c} (T : Edge.CompStruct p q pq)
    (hp : IsIso (HomotopyCategory.homMk p)) :
    IsIso (HomotopyCategory.homMk (triangleEdgeInSlice T)) := by
  let π := simplicialOvercategoryProjection (pointClass c)
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  apply rightFibrations_reflect_edgeInvStruct
    ((isRightFibration_iff_rightFibrations π).1 (isRightFibration_simplicialOvercategoryProjection _))
  exact ⟨((isIso_homMk_iff_nonempty_invStruct _).1 hp).some.ofEq
    (SSet.yonedaEquiv.symm.injective (triangleEdgeInSlice_projection T)).symm⟩

section CommonTriangleTransport

open BifibrantSliceNerve KanAmbientComparison

local instance (priority := 2000) : EnrichedOrdinaryCategory (SSet.{u}) (SSet.{u}) :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

attribute [local instance] liftedModelCategory

/-- The two actual comparison tetrahedra give a coherent cylinder between
the strict and original chart arrows. Their connecting isomorphisms in the
original terminal slice are the ones read from the tetrahedra. -/
theorem CommonKanTriangle.exists_sliceArrowTransport {x y z : spaces.{u} _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) :
    let q := (ambientEdge R.q).ofEq rfl R.target
    let pq := (ambientEdge (R.p ≫ R.q)).ofEq rfl R.target
    ∃ (s : Edge.CompStruct (ambientEdge R.p) q pq)
      (W : (Δ[1] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶ pointSlice spaces.{u} z),
      transportEnd _ SSet.coherentIso.x₀ ≫ W = SSet.yonedaEquiv.symm (triangleEdgeInSlice s).edge ∧
      transportEnd _ SSet.coherentIso.x₁ ≫ W = SSet.yonedaEquiv.symm (triangleEdgeInSlice σ).edge := by
  obtain ⟨s, _, c, ⟨F⟩, ⟨G⟩⟩ := R.exists_sliceComparisons σ
  obtain ⟨W, h₀, h₁⟩ := exists_edgeTransport_of_compositions F G
    (sliceTriangleSide_isIso R.right R.jYEquivalence) (sliceTriangleSide_isIso c R.jXEquivalence)
  exact ⟨s, W, h₀, h₁⟩

end CommonTriangleTransport

private abbrev triangle := (Δ[2] : SSet.{u})

/-- The moving first and last edges of the last-vertex triangle determine
a coherent extension with both supplied end triangles fixed. -/
theorem exists_lastVertexTriangleTransport {C : SSet.{u}} [C.Quasicategory]
    (U W : edge ⊗ interval ⟶ C)
    (h : (stdSimplex.δ (0 : Fin 2) ▷ interval) ≫ U =
      (stdSimplex.δ (1 : Fin 2) ▷ interval) ≫ W)
    (t₀ t₁ : triangle ⟶ C)
    (hu₀ : transportEnd edge SSet.coherentIso.x₀ ≫ U = stdSimplex.δ (2 : Fin 3) ≫ t₀)
    (hu₁ : transportEnd edge SSet.coherentIso.x₁ ≫ U = stdSimplex.δ (2 : Fin 3) ≫ t₁)
    (hw₀ : transportEnd edge SSet.coherentIso.x₀ ≫ W = stdSimplex.δ (0 : Fin 3) ≫ t₀)
    (hw₁ : transportEnd edge SSet.coherentIso.x₁ ≫ W = stdSimplex.δ (0 : Fin 3) ≫ t₁) :
    ∃ T : triangle ⊗ interval ⟶ C,
      transportEnd _ SSet.coherentIso.x₀ ≫ T = t₀ ∧ transportEnd _ SSet.coherentIso.x₁ ≫ T = t₁ ∧
      (stdSimplex.δ (2 : Fin 3) ▷ interval) ≫ T = U ∧
      (stdSimplex.δ (0 : Fin 3) ▷ interval) ≫ T = W := by
  let K := (Λ[2, 1] : SSet.{u})
  let j : K ⟶ triangle := (horn 2 1).ι
  let k := coherentEndpoints.{u}
  let : Mono k := coherentEndpoints_mono
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j k
  let Q : IsPushout (stdSimplex.δ (0 : Fin 2) ▷ interval) (stdSimplex.δ (1 : Fin 2) ▷ interval)
      (horn₂₁.ι₀₁ ▷ interval) (horn₂₁.ι₁₂ ▷ interval) :=
    (tensorRight interval).map_isPushout horn₂₁.isPushout
  let B := Q.desc U W h
  let A : triangle ⊗ twoPoints.{u} ⟶ C :=
    { app d := ↾fun uv ↦ if uv.2.down then t₁.app d uv.1 else t₀.app d uv.1
      naturality {d d'} φ := by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, ⟨v⟩⟩
        cases v
        · exact ConcreteCategory.congr_hom (t₀.naturality φ) x
        · exact ConcreteCategory.congr_hom (t₁.naturality φ) x }
  have value (v : Bool) : (lift (𝟙 triangle) { app _ := ↾fun _ ↦ ULift.up v }) ≫ A =
      (if v then t₁ else t₀) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    cases v <;> rfl
  have endpoint (M : SSet.{u}) (v : Bool) :
      (lift (𝟙 M) { app _ := ↾fun _ ↦ ULift.up v }) ≫ (M ◁ k) =
        transportEnd M (if v then coherentIso.x₁ else coherentIso.x₀) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro x
      cases v <;> rfl
  have hB (v : Bool) : transportEnd K (if v then coherentIso.x₁ else coherentIso.x₀) ≫ B =
      j ≫ (if v then t₁ else t₀) := by
    apply horn₂₁.isPushout.hom_ext
    · rw [← transportEnd_natural_assoc, Q.inl_desc, ← Category.assoc]
      have hj : horn₂₁.ι₀₁ ≫ j = stdSimplex.δ (2 : Fin 3) := by simp [j]
      rw [hj]
      cases v
      · exact hu₀
      · exact hu₁
    · rw [← transportEnd_natural_assoc, Q.inr_desc, ← Category.assoc]
      have hj : horn₂₁.ι₁₂ ≫ j = stdSimplex.δ (0 : Fin 3) := by simp [j]
      rw [hj]
      cases v
      · exact hw₀
      · exact hw₁
  have hagree : (j ▷ twoPoints.{u}) ≫ A = (K ◁ k) ≫ B := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨v⟩⟩
    have eq := ConcreteCategory.congr_hom (NatTrans.congr_app (hB v) d) x
    have hl := ConcreteCategory.congr_hom (NatTrans.congr_app (endpoint K v) d) x
    change ((j ▷ twoPoints.{u}) ≫ A).app d (x, ULift.up v) =
      B.app d (((K ◁ k).app d) (x, ULift.up v))
    have hright := congrArg (B.app d) hl
    cases v
    · exact eq.symm.trans hright.symm
    · exact eq.symm.trans hright.symm
  let sq : CommSq (P.isPushout.desc A B hagree) P.ι (terminal.from C)
      (terminal.from (triangle ⊗ interval)) := ⟨terminalIsTerminal.hom_ext _ _⟩
  have hj : innerAnodyneExtensions j := fun _ _ _ hp ↦ hp _
    (innerHornInclusions.intro (1 : Fin 3) (by decide) (by decide))
  let : sq.HasLift := (((quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance)
    P.ι (categoricalAnodyneExtensions_pushoutObjObjι P (Or.inl hj.categoricalEquivalence))).sq_hasLift sq
  have hl : P.inl ≫ P.ι = triangle ◁ k := P.inl_ι
  have hr : P.inr ≫ P.ι = j ▷ interval := P.inr_ι
  have hA : (triangle ◁ k) ≫ sq.lift = A := by
    rw [← hl, Category.assoc, sq.fac_left, IsPushout.inl_desc]
  have hT : (j ▷ interval) ≫ sq.lift = B := by
    rw [← hr, Category.assoc, sq.fac_left, IsPushout.inr_desc]
  refine ⟨sq.lift, ?_, ?_, ?_, ?_⟩
  · have h₀ := endpoint triangle false
    simp only [Bool.false_eq_true, ite_false] at h₀
    rw [← h₀, Category.assoc, hA]
    exact value false
  · have h₁ := endpoint triangle true
    simp only [ite_true] at h₁
    rw [← h₁, Category.assoc, hA]
    exact value true
  · have hj : horn₂₁.ι₀₁ ≫ j = stdSimplex.δ (2 : Fin 3) := by simp [j]
    rw [← hj, comp_whiskerRight_assoc, hT, Q.inl_desc]
  · have hj : horn₂₁.ι₁₂ ≫ j = stdSimplex.δ (0 : Fin 3) := by simp [j]
    rw [← hj, comp_whiskerRight_assoc, hT, Q.inr_desc]

private abbrev fatLastTriangle : fatJoin pt edge ⟶ triangle :=
  fatJoinComparison pt edge ≫ (HigherToposTheory.simplicialJoinStdIso 0 1).hom

private theorem fatLastTriangle_inr : fatJoinInr pt edge ≫ fatLastTriangle.{u} = stdSimplex.δ (0 : Fin 3) := by
  dsimp only [fatLastTriangle]
  rw [fatJoinInr_comparison_assoc, HigherToposTheory.simplicialJoinStdIso_inr]
  apply congrArg SSet.stdSimplex.map
  decide

/-- A coherent transport between thin last-vertex triangles gives the fat
transport with both last-vertex classifiers held exactly at its endpoints. -/
theorem exists_fatLastVertexTransport {C : SSet.{u}} [C.Quasicategory]
    (U W : edge ⊗ interval ⟶ C)
    (h : (stdSimplex.δ (0 : Fin 2) ▷ interval) ≫ U =
      (stdSimplex.δ (1 : Fin 2) ▷ interval) ≫ W)
    (t₀ t₁ : triangle ⟶ C)
    (hu₀ : transportEnd edge SSet.coherentIso.x₀ ≫ U = stdSimplex.δ (2 : Fin 3) ≫ t₀)
    (hu₁ : transportEnd edge SSet.coherentIso.x₁ ≫ U = stdSimplex.δ (2 : Fin 3) ≫ t₁)
    (hw₀ : transportEnd edge SSet.coherentIso.x₀ ≫ W = stdSimplex.δ (0 : Fin 3) ≫ t₀)
    (hw₁ : transportEnd edge SSet.coherentIso.x₁ ≫ W = stdSimplex.δ (0 : Fin 3) ≫ t₁) :
    ∃ V : fatJoin pt edge ⊗ interval ⟶ C,
      (fatJoinInr pt edge ▷ interval) ≫ V = W ∧
      transportEnd _ SSet.coherentIso.x₀ ≫ V = fatLastTriangle ≫ t₀ ∧
      transportEnd _ SSet.coherentIso.x₁ ≫ V = fatLastTriangle ≫ t₁ := by
  obtain ⟨T, h₀, h₁, _, hW⟩ := exists_lastVertexTriangleTransport U W h t₀ t₁ hu₀ hu₁ hw₀ hw₁
  refine ⟨(fatLastTriangle ▷ interval) ≫ T, ?_, ?_, ?_⟩
  · rw [← comp_whiskerRight_assoc, fatLastTriangle_inr, hW]
  · rw [transportEnd_natural_assoc, h₀]
  · rw [transportEnd_natural_assoc, h₁]

private abbrev nativeLastTriangle {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y)
    (a : (boundarySlice e) _⦋0⦌) : triangle ⟶ C :=
  (HigherToposTheory.simplicialJoinStdIso 0 1).inv ≫
    (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) pt
      (pointClass a ≫ (nativeBaseIso e).hom)).val

/-- The last-vertex triangle at the fixed point is read using the actual
iterated-slice isomorphism. The fat extension retains that same triangle. -/
theorem fatBoundaryBaseMap_identity_triangle {C : SSet.{u}} {x y : C _⦋0⦌}
    (e : Edge x y) (a : (boundarySlice e) _⦋0⦌) :
    stdSimplex.δ (0 : Fin 3) ≫ nativeLastTriangle e a = SSet.yonedaEquiv.symm e.edge ∧
    fatLastTriangle ≫ nativeLastTriangle e a =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) pt
        (pointClass a ≫ fatBoundaryBaseMap e)).val := by
  constructor
  · have h : stdSimplex.δ (0 : Fin 3) ≫ (HigherToposTheory.simplicialJoinStdIso.{u} 0 1).inv =
        simplicialJoinInr pt edge := by
      apply (Iso.comp_inv_eq (HigherToposTheory.simplicialJoinStdIso 0 1)).2
      rw [← fatJoinInr_comparison, Category.assoc]
      exact fatLastTriangle_inr.symm
    dsimp only [nativeLastTriangle]
    rw [← Category.assoc, h]
    exact (simplicialOvercategoryHomEquiv _ _ _).property
  · dsimp only [nativeLastTriangle, fatLastTriangle, fatBoundaryBaseMap]
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc (pointClass a), fatOvercategoryHomEquiv_comparison]

private abbrev lowerLastEdge (i : ℕ) : edge ⟶ Lower.{u} i ⊗ edge :=
  edgeParameter ≫ (lowerPoint i ▷ edge)

private theorem lowerLastEdge_snd (i : ℕ) : lowerLastEdge.{u} i ≫ snd _ _ = 𝟙 edge := by
  simp [lowerLastEdge, edgeParameter]

private theorem fatCylinderEvaluation_cone {C : SSet.{u}} {x y : C _⦋0⦌}
    (e : Edge x y) (i : ℕ) (l : pt ⟶ fatOvercategory (cylinderDiagram e (Lower i))) :
    (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) pt
      (l ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i) ≫ equatorLower i))).val =
        fatJoin.map (𝟙 pt) (lowerLastEdge i) ≫
          (fatOvercategoryHomEquiv (cylinderDiagram e (Lower i)) pt l).val := by
  rw [fatCylinderEvaluation, fatCylinderRestrict, fatRestrict_comp, fatRestrict_probe]

section Hemisphere

variable {C : SSet.{u}} [C.Quasicategory] {x₀ y₀ x y : C _⦋0⦌}

variable (e : Edge x y) (i : ℕ) in
private abbrev fatSourceSphere :=
  pullback.fst (sphereLow (y := y) i) (fatCylinderTop e (Lower i))

variable (e : Edge x y) (i : ℕ) in
private abbrev fatSourceLower :=
  pullback.snd (sphereLow (y := y) i) (fatCylinderTop e (Lower i))

variable (e : Edge x y) (i : ℕ) in
private abbrev fatTargetUpper :=
  pullback.fst (equatorUp (y := y) i) (fatCylinderTop e (Equator i))

variable (e : Edge x y) (i : ℕ) in
private abbrev fatTargetEquator :=
  pullback.snd (equatorUp (y := y) i) (fatCylinderTop e (Equator i))

variable (e : Edge x y) (i : ℕ) in
private abbrev fatSourceUnbased :=
  pullback.fst (fatHemisphereSourceEvaluation e i) (fatBoundaryBaseMap e)

variable (e : Edge x y) (i : ℕ) in
private abbrev fatTargetUnbased :=
  pullback.fst (fatHemisphereTargetEvaluation e i) (fatBoundaryBaseMap e)

set_option maxHeartbeats 1200000 in
/-- Transport the two legs of a fat hemisphere probe together. Both families retain the specified last-vertex cylinder and share the same lower face. -/
theorem exists_fatHemisphereTransport (e₀ : Edge x₀ y₀) (i : ℕ)
    (s₀ : pt ⟶ fatHemisphereSource e₀ i)
    (W : edge ⊗ interval ⟶ C)
    (hW₀ : transportEnd edge SSet.coherentIso.x₀ ≫ W = SSet.yonedaEquiv.symm e₀.edge)
    (V : fatJoin pt edge ⊗ interval ⟶ C)
    (hVbase : (fatJoinInr pt edge ▷ interval) ≫ V = W)
    (hV₀ : transportEnd (fatJoin pt edge) SSet.coherentIso.x₀ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) pt
        (s₀ ≫ fatHemisphereSourceEvaluation e₀ i)).val) :
    ∃ (H : fatJoin pt (Lower i ⊗ edge) ⊗ interval ⟶ C)
      (G : fatJoin pt (Sphere i) ⊗ interval ⟶ C),
      transportEnd _ SSet.coherentIso.x₀ ≫ H =
        (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Lower i)) pt (s₀ ≫ fatSourceLower e₀ i)).val ∧
      transportEnd _ SSet.coherentIso.x₀ ≫ G =
        (fatOvercategoryHomEquiv (SSet.const y₀ : Sphere i ⟶ C) pt (s₀ ≫ fatSourceSphere e₀ i)).val ∧
      (fatJoin.map (𝟙 pt) (lowerLastEdge i) ▷ interval) ≫ H = V ∧
      (fatJoin.map (𝟙 pt) (lowerSphere i) ▷ interval) ≫ G =
        (fatJoin.map (𝟙 pt) (SSet.ι₁ : Lower i ⟶ Lower i ⊗ edge) ▷ interval) ≫ H ∧
      (fatJoinInr pt (Lower i ⊗ edge) ▷ interval) ≫ H = (snd (Lower i) edge ▷ interval) ≫ W ∧
      (fatJoinInr pt (Sphere i) ▷ interval) ≫ G =
        ((SSet.stdSimplex.isTerminalObj₀.from (Sphere.{u} i) ≫ stdSimplex.δ (0 : Fin 2)) ▷ interval) ≫ W := by
  let K := Lower.{u} i ⊗ edge
  let j := lowerLastEdge.{u} i
  let R := Sphere.{u} i
  let z : Lower.{u} i ⟶ K := SSet.ι₁
  let L₀ := (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Lower i)) pt (s₀ ≫ fatSourceLower e₀ i)).val
  let G₀ := (fatOvercategoryHomEquiv (SSet.const y₀ : R ⟶ C) pt (s₀ ≫ fatSourceSphere e₀ i)).val
  let D := (snd (Lower i) edge ▷ interval) ≫ W
  let E := ((SSet.stdSimplex.isTerminalObj₀.from R ≫ stdSimplex.δ (0 : Fin 2)) ▷ interval) ≫ W
  have h₀L : fatJoinInr pt K ≫ L₀ = cylinderDiagram e₀ (Lower i) :=
    (fatOvercategoryHomEquiv _ _ _).property
  have h₀G : fatJoinInr pt R ≫ G₀ = SSet.const y₀ := (fatOvercategoryHomEquiv _ _ _).property
  let : Mono j := mono_of_mono_fac (lowerLastEdge_snd i)
  have hd : transportEnd K SSet.coherentIso.x₀ ≫ D = fatJoinInr pt K ≫ L₀ := by
    dsimp only [D]
    rw [transportEnd_natural_assoc, hW₀, h₀L]
    rfl
  have hs : transportEnd (fatJoin pt edge) SSet.coherentIso.x₀ ≫ V = fatJoin.map (𝟙 pt) j ≫ L₀ := by
    rw [hV₀]
    exact fatCylinderEvaluation_cone e₀ i (s₀ ≫ fatSourceLower e₀ i)
  have hj : (fatJoinInr pt edge ▷ interval) ≫ V = (j ▷ interval) ≫ D := by
    dsimp only [D, j]
    rw [hVbase, ← comp_whiskerRight_assoc, lowerLastEdge_snd, id_whiskerRight, Category.id_comp]
  obtain ⟨H, H₀, Hb, Hj⟩ := exists_fatConeTransport (A := edge) (K := K) j L₀ D V hd hs hj
  let V' := (fatJoin.map (𝟙 pt) z ▷ interval) ≫ H
  have hz : z ≫ snd (Lower i) edge = stdSimplex.isTerminalObj₀.from (Lower i) ≫ stdSimplex.δ (0 : Fin 2) := by
    rw [SSet.ι₁_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have hbase' : (fatJoinInr pt (Lower i) ▷ interval) ≫ V' = (lowerSphere i ▷ interval) ≫ E := by
    dsimp only [V', E]
    rw [← comp_whiskerRight_assoc, fatJoin.inr_map, comp_whiskerRight_assoc, Hb]
    dsimp only [D]
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hz, ← Category.assoc]
    congr 2
  have h₀c : fatJoin.map (𝟙 pt) (lowerSphere i) ≫ G₀ = fatJoin.map (𝟙 pt) z ≫ L₀ := by
    have hh : (s₀ ≫ fatSourceSphere e₀ i) ≫ sphereLow (y := y₀) i =
        (s₀ ≫ fatSourceLower e₀ i) ≫ fatCylinderTop e₀ (Lower i) := by
      simp only [Category.assoc]
      exact congrArg (s₀ ≫ ·) (pullback.condition (f := sphereLow (y := y₀) i)
        (g := fatCylinderTop e₀ (Lower i)))
    have h := congrArg (fun m ↦ (fatOvercategoryHomEquiv (SSet.const y₀ : Lower i ⟶ C) pt m).val) hh
    simpa only [sphereLow, fatCylinderTop, fatRestrict_probe] using h
  let : Mono (lowerSphere.{u} i) := lowerSphere_mono i
  obtain ⟨G, G₀', Gb, Gj⟩ := exists_fatConeTransport (lowerSphere i) G₀ E V'
    (by dsimp only [E]; rw [transportEnd_natural_assoc, hW₀, Category.assoc,
      e₀.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const, h₀G])
    (by dsimp only [V']; rw [transportEnd_natural_assoc, H₀, h₀c]) hbase'
  exact ⟨H, G, H₀, G₀', Hj, Gj, Hb, Gb⟩

set_option maxHeartbeats 1200000 in
/-- Transport the two legs of a fat hemisphere probe together. The endpoint
of the specified last-vertex cylinder is read on the literal identity of
`a`, and restriction uses the original equator and the original upper face. -/
theorem exists_fatHemisphereTransport_atIdentity (e₀ : Edge x₀ y₀) (e : Edge x y) (i : ℕ)
    (s₀ : pt ⟶ fatHemisphereSource e₀ i) (a : (boundarySlice e) _⦋0⦌)
    (W : edge ⊗ interval ⟶ C)
    (hW₀ : transportEnd edge SSet.coherentIso.x₀ ≫ W = SSet.yonedaEquiv.symm e₀.edge)
    (hW₁ : transportEnd edge SSet.coherentIso.x₁ ≫ W = SSet.yonedaEquiv.symm e.edge)
    (V : fatJoin pt edge ⊗ interval ⟶ C)
    (hVbase : (fatJoinInr pt edge ▷ interval) ≫ V = W)
    (hV₀ : transportEnd (fatJoin pt edge) SSet.coherentIso.x₀ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) pt
        (s₀ ≫ fatHemisphereSourceEvaluation e₀ i)).val)
    (hV₁ : transportEnd (fatJoin pt edge) SSet.coherentIso.x₁ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) pt
        (pointClass a ≫ fatBoundaryBaseMap e)).val) :
    ∃ (H : fatJoin pt (Lower i ⊗ edge) ⊗ interval ⟶ C)
      (G : fatJoin pt (Sphere i) ⊗ interval ⟶ C)
      (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i),
      transportEnd _ SSet.coherentIso.x₀ ≫ H =
        (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Lower i)) pt (s₀ ≫ fatSourceLower e₀ i)).val ∧
      transportEnd _ SSet.coherentIso.x₀ ≫ G =
        (fatOvercategoryHomEquiv (SSet.const y₀ : Sphere i ⟶ C) pt (s₀ ≫ fatSourceSphere e₀ i)).val ∧
      (fatJoin.map (𝟙 pt) (lowerLastEdge i) ▷ interval) ≫ H = V ∧
      (fatJoin.map (𝟙 pt) (lowerSphere i) ▷ interval) ≫ G =
        (fatJoin.map (𝟙 pt) (SSet.ι₁ : Lower i ⟶ Lower i ⊗ edge) ▷ interval) ≫ H ∧
      let lower := s.left ≫ fatSourceUnbased e i ≫ fatSourceLower e i
      let sphere := s.left ≫ fatSourceUnbased e i ≫ fatSourceSphere e i
      (fatOvercategoryHomEquiv (cylinderDiagram e (Lower i)) pt lower).val =
        transportEnd _ SSet.coherentIso.x₁ ≫ H ∧
      (fatOvercategoryHomEquiv (SSet.const y : Sphere i ⟶ C) pt sphere).val =
        transportEnd _ SSet.coherentIso.x₁ ≫ G ∧
      lower ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i) ≫ equatorLower i) =
        pointClass a ≫ fatBoundaryBaseMap e ∧
      (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i =
        lower ≫ fatCylinderRestrict e (equatorLower i) ∧
      (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i =
        sphere ≫ sphereUp (y := y) i := by
  let K := Lower.{u} i ⊗ edge
  let R := Sphere.{u} i
  let z : Lower.{u} i ⟶ K := SSet.ι₁
  obtain ⟨H, G, H₀, G₀', Hj, Gj, Hb, Gb⟩ := exists_fatHemisphereTransport e₀ i s₀ W hW₀ V hVbase hV₀
  let H₁ := transportEnd (fatJoin pt K) SSet.coherentIso.x₁ ≫ H
  let G₁ := transportEnd (fatJoin pt R) SSet.coherentIso.x₁ ≫ G
  have Hb₁ : fatJoinInr pt K ≫ H₁ = cylinderDiagram e (Lower i) := by
    dsimp only [H₁]
    rw [← transportEnd_natural_assoc, Hb, transportEnd_natural_assoc, hW₁]
    rfl
  have Gb₁ : fatJoinInr pt R ≫ G₁ = SSet.const y := by
    dsimp only [G₁]
    rw [← transportEnd_natural_assoc, Gb, transportEnd_natural_assoc, hW₁, Category.assoc,
      e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  let lower := (fatOvercategoryHomEquiv (cylinderDiagram e (Lower i)) pt).symm ⟨H₁, Hb₁⟩
  let sphere := (fatOvercategoryHomEquiv (SSet.const y : R ⟶ C) pt).symm ⟨G₁, Gb₁⟩
  have hlower : (fatOvercategoryHomEquiv _ _ lower).val = H₁ := by
    dsimp only [lower]
    rw [Equiv.apply_symm_apply]
  have hsphere : (fatOvercategoryHomEquiv _ _ sphere).val = G₁ := by
    dsimp only [sphere]
    rw [Equiv.apply_symm_apply]
  have hcompat : sphere ≫ sphereLow i = lower ≫ fatCylinderTop e (Lower i) := by
    apply (fatOvercategoryHomEquiv (SSet.const y : Lower i ⟶ C) pt).injective
    apply Subtype.ext
    rw [sphereLow, fatCylinderTop, fatRestrict_probe, fatRestrict_probe, hsphere, hlower]
    dsimp only [H₁, G₁]
    rw [← transportEnd_natural_assoc, ← transportEnd_natural_assoc, Gj]
  have heval : lower ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i) ≫ equatorLower i) =
      pointClass a ≫ fatBoundaryBaseMap e := by
    apply (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) pt).injective
    apply Subtype.ext
    rw [fatCylinderEvaluation_cone, hlower, ← hV₁]
    dsimp only [H₁]
    rw [← transportEnd_natural_assoc, Hj]
  let src := pullback.lift sphere lower hcompat
  have hsrc : src ≫ fatHemisphereSourceEvaluation e i = pointClass a ≫ fatBoundaryBaseMap e := by
    rw [fatHemisphereSourceEvaluation, ← Category.assoc, pullback.lift_snd]
    exact heval
  let s := liftToClassifierPullback (fatBoundaryBaseMap e) (Over.mk (pointClass a))
    (Over.mk (fatHemisphereSourceEvaluation e i)) src hsrc
  refine ⟨H, G, s, H₀, G₀', Hj, Gj, ?_⟩
  have hs : s.left = pullback.lift src (pointClass a) hsrc := rfl
  have hsl : s.left ≫ fatSourceUnbased e i ≫ fatSourceLower e i = lower := by
    rw [hs]
    change pullback.lift src (pointClass a) hsrc ≫ pullback.fst _ _ ≫ pullback.snd _ _ = lower
    rw [pullback.lift_fst_assoc]
    exact pullback.lift_snd _ _ _
  have hsg : s.left ≫ fatSourceUnbased e i ≫ fatSourceSphere e i = sphere := by
    rw [hs]
    change pullback.lift src (pointClass a) hsrc ≫ pullback.fst _ _ ≫ pullback.fst _ _ = sphere
    rw [pullback.lift_fst_assoc]
    exact pullback.lift_fst _ _ _
  have ht : (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i =
      s.left ≫ fatSourceUnbased e i ≫ fatHemisphereRestriction e i := by
    rw [Over.comp_left, Category.assoc]
    change s.left ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ = _
    rw [pullback.lift_fst]
    rfl
  dsimp only
  rw [hsl, hsg]
  refine ⟨hlower, hsphere, heval, ?_, ?_⟩
  · rw [← Category.assoc, ht, Category.assoc, Category.assoc]
    change s.left ≫ fatSourceUnbased e i ≫ pullback.lift _ _ _ ≫ pullback.snd _ _ = _
    rw [pullback.lift_snd, ← reassoc_of% hsl]
  · rw [← Category.assoc, ht, Category.assoc, Category.assoc]
    change s.left ≫ fatSourceUnbased e i ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ = _
    rw [pullback.lift_fst, ← reassoc_of% hsg]

end Hemisphere

section StrictIdentity

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

/-- The input to transport is the literal enriched lower and sphere family
of the universal strict probe over the third space. Its last-vertex diagram
is the restriction of the original coherent extension of that family. -/
theorem exists_strictHemisphereIdentityFatSource
    {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
    {D : SSet.{u+1}} (J : nerve Z ⟶ D) (i : ℕ) :
    let A := (kanPostcompose (p ≫ q)).obj (strictHemisphereSource p q i)
    let m := fst A.val.left (Δ[0] : SSet.{u})
    let hm : m ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom := rfl
    let e₀ := strictSliceNerveEdge (boundaryChartMap p q)
    let l := (pointRelabel ▷ Lower.{u+1} i) ≫
      liftEnrichedFamily (lowerUniverseIso i) (strictLowerEnriched p q A i m hm)
    let g := (pointRelabel ▷ Sphere.{u+1} i) ≫
      liftEnrichedFamily (equatorUniverseIso (i + 1)) (strictSphereEnriched p q A i m hm)
    ∃ (w : ((Δ[0] : SSet.{u+1}) ◁ lowerSphere i) ≫ g =
        l ≫ probePostcompose (SSet.const (coherentNerveEdgeEquiv _ _ e₀)))
      (s : (Δ[0] : SSet.{u+1}) ⟶ fatHemisphereSource (chartArrow J e₀) i)
      (a₀ : (boundarySlice (chartArrow J e₀)) _⦋0⦌),
      s = coherentHemisphereSource J e₀ i l g w ∧
      s ≫ fatHemisphereSourceEvaluation (chartArrow J e₀) i =
        pointClass a₀ ≫ fatBoundaryBaseMap (chartArrow J e₀) ∧
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm (chartArrow J e₀).edge) (Δ[0] : SSet.{u+1})
        (s ≫ fatHemisphereSourceEvaluation (chartArrow J e₀) i)).val =
        fatJoin.map (𝟙 (Δ[0] : SSet.{u+1})) edgeParameter ≫
          (coherentArrowExtensionPrism J e₀).extension
            ((pointRelabel ▷ (Δ[0] : SSet.{u+1})) ≫
              liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋0⦌) (strictLastEnriched p q A i m hm)) := by
  dsimp only
  let A := (kanPostcompose (p ≫ q)).obj (strictHemisphereSource p q i)
  let m := fst A.val.left (Δ[0] : SSet.{u})
  have hm : m ≫ strictSphereBase p q i = fst _ _ ≫ A.val.hom := rfl
  obtain ⟨w, _, b, s, _, hb, hs, _, _⟩ := exists_strictHemispherePointInSlice p q J A i m hm
  let a₀ := SSet.yonedaEquiv b
  have ha₀ : pointClass a₀ = b := by
    change SSet.const (SSet.yonedaEquiv b) = b
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have he : s.left ≫ fatSourceUnbased _ i ≫ fatHemisphereSourceEvaluation _ i = b ≫ fatBoundaryBaseMap _ := by
    rw [pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ fatBoundaryBaseMap _) (Over.w s)
  refine ⟨w, s.left ≫ fatSourceUnbased _ i, a₀, hs, ?_, ?_⟩
  · rw [Category.assoc, he, ha₀]
  · rw [Category.assoc, he]
    exact hb

end StrictIdentity

end

end HigherToposTheory.RelativeHomotopyBoundary
