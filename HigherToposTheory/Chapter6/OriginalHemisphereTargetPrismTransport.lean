module

import all HigherToposTheory.Chapter6.OriginalHemisphereStrictTargetHomotopy

/-!
# Transport of fat target prisms across the retained cylinder

HTT Remark 6.5.1.5 (April 2017, printed p. 660, PDF p. 678). A based
`HemisphereChartPrism` in `fatHemisphereTargetInSlice e₀ i` over `pointClass a₀`
transports across a shared moving base cylinder `(W, V)` to a based
`HemisphereChartPrism` in `fatHemisphereTargetInSlice e i` over `pointClass a`
connecting the terminal ends of any two compatible fat target transport
cylinders. Applying this to the single retained Cartesian cylinder of
`CommonKanTriangle` yields a joint-final transported source `s` whose literal
hemisphere restriction is joined by a `HemisphereChartPrism` over `a` to the
transported constant-upper strict target probe `w_eq₁` of `m_eq`, for
arbitrary degree `i : ℕ` without terminality.
-/

open CategoryTheory Opposite Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

section FatPrismTransport

private abbrev pPt := (Δ[0] : SSet.{u})
private abbrev pEdge := (Δ[1] : SSet.{u})
private abbrev pInt := SSet.coherentIso.{u}
private abbrev twoPt := pPt.{u} ⨿ pPt.{u}

private def twoPtZero : pPt.{u} ⟶ twoPoints.{u} where
  app _ := ↾fun _ ↦ ULift.up false

private def twoPtOne : pPt.{u} ⟶ twoPoints.{u} where
  app _ := ↾fun _ ↦ ULift.up true

private def twoPtIsoTwoPoints : twoPt.{u} ≅ twoPoints.{u} where
  hom := coprod.desc twoPtZero.{u} twoPtOne.{u}
  inv :=
    { app d := ↾fun b ↦
        if b.down then
          (coprod.inr : pPt.{u} ⟶ twoPt.{u}).app d
            (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
        else
          (coprod.inl : pPt.{u} ⟶ twoPt.{u}).app d
            (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
      naturality {d d'} φ := by
        apply ConcreteCategory.hom_ext
        rintro ⟨b⟩
        cases b
        · have h := ConcreteCategory.congr_hom
            ((coprod.inl : pPt.{u} ⟶ twoPt.{u}).naturality φ)
            (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
          have hx : pPt.map φ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) =
              stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0) :=
            stdSimplex.objEquiv.injective (by ext j; simp [Fin.eq_zero])
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx] at h
          exact h
        · have h := ConcreteCategory.congr_hom
            ((coprod.inr : pPt.{u} ⟶ twoPt.{u}).naturality φ)
            (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
          have hx : pPt.map φ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) =
              stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0) :=
            stdSimplex.objEquiv.injective (by ext j; simp [Fin.eq_zero])
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hx] at h
          exact h }
  hom_inv_id := by
    apply coprod.hom_ext
    · rw [Category.comp_id, coprod.inl_desc_assoc]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      have hx : x = stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0) :=
        stdSimplex.objEquiv.injective (by ext j; simp [Fin.eq_zero])
      subst hx; rfl
    · rw [Category.comp_id, coprod.inr_desc_assoc]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
      have hx : x = stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0) :=
        stdSimplex.objEquiv.injective (by ext j; simp [Fin.eq_zero])
      subst hx; rfl
  inv_hom_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨b⟩
    cases b
    · have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (coprod.inl_desc twoPtZero.{u} twoPtOne.{u}) d)
        (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      exact h
    · have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (coprod.inr_desc twoPtZero.{u} twoPtOne.{u}) d)
        (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      exact h

private abbrev twoPtIncl : twoPt.{u} ⟶ pInt.{u} :=
  coprod.desc (SSet.const SSet.coherentIso.x₀) (SSet.const SSet.coherentIso.x₁)

private theorem twoPtIncl_eq : twoPtIncl.{u} = twoPtIsoTwoPoints.hom ≫ coherentEndpoints.{u} := by
  apply coprod.hom_ext
  · rw [twoPtIncl, coprod.inl_desc, twoPtIsoTwoPoints, coprod.inl_desc_assoc]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  · rw [twoPtIncl, coprod.inr_desc, twoPtIsoTwoPoints, coprod.inr_desc_assoc]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private instance : Mono twoPtIncl.{u} := by
  rw [twoPtIncl_eq]
  have : Mono coherentEndpoints.{u} := coherentEndpoints_mono
  infer_instance

private theorem isPushout_twoPt :
    IsPushout (initial.to pPt.{u}) (initial.to pPt.{u})
      (coprod.inl : pPt.{u} ⟶ twoPt.{u}) (coprod.inr : pPt.{u} ⟶ twoPt.{u}) :=
  { w := initialIsInitial.hom_ext _ _
    isColimit' := ⟨PushoutCocone.IsColimit.mk _
      (fun s => coprod.desc s.inl s.inr)
      (fun s => coprod.inl_desc s.inl s.inr)
      (fun s => coprod.inr_desc s.inl s.inr)
      (fun _ _ h₁ h₂ => coprod.hom_ext (h₁.trans (coprod.inl_desc _ _).symm)
        (h₂.trans (coprod.inr_desc _ _).symm))⟩ }

private theorem isPushout_fatJoin_twoPt (K : SSet.{u}) :
    IsPushout (fatJoin.map (initial.to pPt.{u}) (𝟙 K))
      (fatJoin.map (initial.to pPt.{u}) (𝟙 K))
      (fatJoin.map (coprod.inl : pPt.{u} ⟶ twoPt.{u}) (𝟙 K))
      (fatJoin.map (coprod.inr : pPt.{u} ⟶ twoPt.{u}) (𝟙 K)) := by
  have := fatJoinFixedRight_preservesConnectedColimits K WalkingSpan
  exact isPushout_twoPt.map (fatJoinFixedRight K)

set_option maxHeartbeats 1200000 in
/-- Transport a coherent prism of fat cones `prism₀ : fatJoin coherentIso K ⟶ C`
along a moving subcone `subcone : fatJoin coherentIso A ⊗ coherentIso ⟶ C`
while keeping both endpoint cylinders `end₀, end₁ : fatJoin Δ[0] K ⊗ coherentIso ⟶ C`
strictly fixed. -/
theorem exists_fatConePrismTransport {C A K : SSet.{u}} [C.Quasicategory]
    (j : A ⟶ K) [Mono j]
    (prism₀ : fatJoin pInt K ⟶ C)
    (diagram : K ⊗ pInt ⟶ C)
    (subcone : fatJoin pInt A ⊗ pInt ⟶ C)
    (end₀ end₁ : fatJoin pPt K ⊗ pInt ⟶ C)
    (hs₀ : transportEnd (fatJoin pInt A) SSet.coherentIso.x₀ ≫ subcone =
      fatJoin.map (𝟙 pInt) j ≫ prism₀)
    (he₀_t₀ : transportEnd (fatJoin pPt K) SSet.coherentIso.x₀ ≫ end₀ =
      fatJoin.map (SSet.const SSet.coherentIso.x₀) (𝟙 K) ≫ prism₀)
    (he₁_t₀ : transportEnd (fatJoin pPt K) SSet.coherentIso.x₀ ≫ end₁ =
      fatJoin.map (SSet.const SSet.coherentIso.x₁) (𝟙 K) ≫ prism₀)
    (he₀_base : (fatJoinInr pPt K ▷ pInt) ≫ end₀ = diagram)
    (he₁_base : (fatJoinInr pPt K ▷ pInt) ≫ end₁ = diagram)
    (he₀_j : (fatJoin.map (𝟙 pPt) j ▷ pInt) ≫ end₀ =
      (fatJoin.map (SSet.const SSet.coherentIso.x₀) (𝟙 A) ▷ pInt) ≫ subcone)
    (he₁_j : (fatJoin.map (𝟙 pPt) j ▷ pInt) ≫ end₁ =
      (fatJoin.map (SSet.const SSet.coherentIso.x₁) (𝟙 A) ▷ pInt) ≫ subcone) :
    ∃ Φ : fatJoin pInt K ⊗ pInt ⟶ C,
      transportEnd (fatJoin pInt K) SSet.coherentIso.x₀ ≫ Φ = prism₀ ∧
      (fatJoin.map (𝟙 pInt) j ▷ pInt) ≫ Φ = subcone ∧
      (fatJoin.map (SSet.const SSet.coherentIso.x₀) (𝟙 K) ▷ pInt) ≫ Φ = end₀ ∧
      (fatJoin.map (SSet.const SSet.coherentIso.x₁) (𝟙 K) ▷ pInt) ≫ Φ = end₁ := by
  let E : SSet.{u} := ⊥_ SSet.{u}
  let k : twoPt.{u} ⟶ pInt.{u} := twoPtIncl
  let a := fatJoin.map k (𝟙 A)
  let b := fatJoin.map (𝟙 twoPt.{u}) j
  let W := pushout a b
  let w : W ⟶ fatJoin pInt K := fatJoinPushoutMap k j
  let : Mono w := mono_fatJoinPushoutMap k j
  let : IsIso (fatJoinInr E K) := isIso_fatJoinInr_of_isInitial (E := E) initialIsInitial K
  let QtwoK : IsPushout
      (fatJoin.map (initial.to pPt.{u}) (𝟙 K) ▷ pInt)
      (fatJoin.map (initial.to pPt.{u}) (𝟙 K) ▷ pInt)
      (fatJoin.map (coprod.inl : pPt.{u} ⟶ twoPt.{u}) (𝟙 K) ▷ pInt)
      (fatJoin.map (coprod.inr : pPt.{u} ⟶ twoPt.{u}) (𝟙 K) ▷ pInt) :=
    (tensorRight pInt.{u}).map_isPushout (isPushout_fatJoin_twoPt K)
  have htwoK : (fatJoin.map (initial.to pPt.{u}) (𝟙 K) ▷ pInt) ≫ end₀ =
      (fatJoin.map (initial.to pPt.{u}) (𝟙 K) ▷ pInt) ≫ end₁ := by
    apply (cancel_epi (fatJoinInr E K ▷ pInt)).1
    rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      fatJoin.inr_map, Category.id_comp, he₀_base, he₁_base]
  let endsTwo : fatJoin twoPt K ⊗ pInt ⟶ C := QtwoK.desc end₀ end₁ htwoK
  have hglue : (a ▷ pInt) ≫ subcone = (b ▷ pInt) ≫ endsTwo := by
    let QtwoA : IsPushout
        (fatJoin.map (initial.to pPt.{u}) (𝟙 A) ▷ pInt)
        (fatJoin.map (initial.to pPt.{u}) (𝟙 A) ▷ pInt)
        (fatJoin.map (coprod.inl : pPt.{u} ⟶ twoPt.{u}) (𝟙 A) ▷ pInt)
        (fatJoin.map (coprod.inr : pPt.{u} ⟶ twoPt.{u}) (𝟙 A) ▷ pInt) :=
      (tensorRight pInt.{u}).map_isPushout (isPushout_fatJoin_twoPt A)
    apply QtwoA.hom_ext
    · rw [← comp_whiskerRight_assoc, ← fatJoin.map_comp, coprod.inl_desc, Category.id_comp,
        ← comp_whiskerRight_assoc, ← fatJoin.map_comp, Category.comp_id, Category.id_comp]
      have hcomm : fatJoin.map (coprod.inl : pPt.{u} ⟶ twoPt.{u}) j =
          fatJoin.map (𝟙 pPt) j ≫ fatJoin.map (coprod.inl : pPt.{u} ⟶ twoPt.{u}) (𝟙 K) := by
        rw [← fatJoin.map_comp, Category.id_comp, Category.comp_id]
      rw [hcomm, comp_whiskerRight_assoc, QtwoK.inl_desc]
      exact he₀_j.symm
    · rw [← comp_whiskerRight_assoc, ← fatJoin.map_comp, coprod.inr_desc, Category.id_comp,
        ← comp_whiskerRight_assoc, ← fatJoin.map_comp, Category.comp_id, Category.id_comp]
      have hcomm : fatJoin.map (coprod.inr : pPt.{u} ⟶ twoPt.{u}) j =
          fatJoin.map (𝟙 pPt) j ≫ fatJoin.map (coprod.inr : pPt.{u} ⟶ twoPt.{u}) (𝟙 K) := by
        rw [← fatJoin.map_comp, Category.id_comp, Category.comp_id]
      rw [hcomm, comp_whiskerRight_assoc, QtwoK.inr_desc]
      exact he₁_j.symm
  let Q : IsPushout (a ▷ pInt) (b ▷ pInt) (pushout.inl a b ▷ pInt) (pushout.inr a b ▷ pInt) :=
    (tensorRight pInt.{u}).map_isPushout (IsPushout.of_hasPushout a b)
  let D := Q.desc subcone endsTwo hglue
  let X := fatJoin pInt K
  have h₁ : pushout.inl a b ≫ w = fatJoin.map (𝟙 pInt) j := pushout.inl_desc _ _ _
  have h₂ : pushout.inr a b ≫ w = fatJoin.map k (𝟙 K) := pushout.inr_desc _ _ _
  let t : pPt ⟶ pInt := SSet.const SSet.coherentIso.x₀
  let : Mono t := SSet.stdSimplex.isTerminalObj₀.mono_from _
  have ht : categoricalEquivalences t := by
    change categoricalEquivalences (SSet.const SSet.coherentIso.x₀ : pPt ⟶ pInt)
    rw [← SSet.coherentIso.sourceInclusion_eq_const]
    exact SSet.coherentIso.categoricalEquivalence_sourceInclusion
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) w t
  have end_tensor (M : SSet.{u}) : M ◁ t = fst M pPt ≫ transportEnd M SSet.coherentIso.x₀ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [t, SSet.comp_const]
  have hends₀ : transportEnd (fatJoin twoPt K) SSet.coherentIso.x₀ ≫ endsTwo =
      fatJoin.map k (𝟙 K) ≫ prism₀ := by
    apply (isPushout_fatJoin_twoPt K).hom_ext
    · rw [← transportEnd_natural_assoc, QtwoK.inl_desc, he₀_t₀, ← Category.assoc,
        ← fatJoin.map_comp, coprod.inl_desc, Category.id_comp]
    · rw [← transportEnd_natural_assoc, QtwoK.inr_desc, he₁_t₀, ← Category.assoc,
        ← fatJoin.map_comp, coprod.inr_desc, Category.id_comp]
  have htop : (w ▷ pPt) ≫ fst X pPt ≫ prism₀ = (W ◁ t) ≫ D := by
    let Q₀ : IsPushout (a ▷ pPt) (b ▷ pPt) (pushout.inl a b ▷ pPt) (pushout.inr a b ▷ pPt) :=
      (tensorRight pPt.{u}).map_isPushout (IsPushout.of_hasPushout a b)
    apply Q₀.hom_ext
    · rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, ← Category.assoc _ w, h₁,
        ← whisker_exchange_assoc, Q.inl_desc, end_tensor, Category.assoc, hs₀]
    · rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, ← Category.assoc _ w, h₂,
        ← whisker_exchange_assoc, Q.inr_desc, end_tensor, Category.assoc, hends₀]
  let sq : CommSq (P.isPushout.desc (fst X pPt ≫ prism₀) D htop) P.ι
      (terminal.from C) (terminal.from (X ⊗ pInt)) := ⟨terminalIsTerminal.hom_ext _ _⟩
  let : sq.HasLift := (((quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance)
    P.ι (categoricalAnodyneExtensions_pushoutObjObjι P (Or.inr ht))).sq_hasLift sq
  have p₁ : P.inl ≫ P.ι = X ◁ t := P.inl_ι
  have p₂ : P.inr ≫ P.ι = w ▷ pInt := P.inr_ι
  have hl : (X ◁ t) ≫ sq.lift = fst X pPt ≫ prism₀ := by
    rw [← p₁, Category.assoc, sq.fac_left, IsPushout.inl_desc]
  have hr : (w ▷ pInt) ≫ sq.lift = D := by
    rw [← p₂, Category.assoc, sq.fac_left, IsPushout.inr_desc]
  refine ⟨sq.lift, ?_, ?_, ?_, ?_⟩
  · let s := lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X)
    have he : s ≫ (X ◁ t) = transportEnd X SSet.coherentIso.x₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [s, t, SSet.comp_const]
    rw [← he, Category.assoc, hl, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  · rw [← h₁, comp_whiskerRight_assoc, hr, Q.inl_desc]
  · have h₀ : (fatJoin.map (coprod.inl : pPt.{u} ⟶ twoPt.{u}) (𝟙 K) ≫ pushout.inr a b) ≫ w =
        fatJoin.map (SSet.const SSet.coherentIso.x₀) (𝟙 K) := by
      rw [Category.assoc, h₂, ← fatJoin.map_comp, coprod.inl_desc, Category.id_comp]
    rw [← h₀, comp_whiskerRight_assoc, hr, comp_whiskerRight_assoc, Q.inr_desc, QtwoK.inl_desc]
  · have h₁' : (fatJoin.map (coprod.inr : pPt.{u} ⟶ twoPt.{u}) (𝟙 K) ≫ pushout.inr a b) ≫ w =
        fatJoin.map (SSet.const SSet.coherentIso.x₁) (𝟙 K) := by
      rw [Category.assoc, h₂, ← fatJoin.map_comp, coprod.inr_desc, Category.id_comp]
    rw [← h₁', comp_whiskerRight_assoc, hr, comp_whiskerRight_assoc, Q.inr_desc, QtwoK.inr_desc]

variable {C : SSet.{u}} [C.Quasicategory] {x₀ y₀ x y : C _⦋0⦌}

omit [C.Quasicategory] in
private theorem fatTargetCylinderEvaluation_cone_gen {T : SSet.{u}}
    (e : Edge x y) (i : ℕ) (l : T ⟶ fatOvercategory (cylinderDiagram e (Equator i))) :
    (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) T
      (l ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i)))).val =
        fatJoin.map (𝟙 T) (equatorLastEdge i) ≫
          (fatOvercategoryHomEquiv (cylinderDiagram e (Equator i)) T l).val := by
  rw [fatCylinderEvaluation, fatCylinderRestrict, fatRestrict_comp, fatRestrict_probe]

set_option maxHeartbeats 1800000 in
/-- Transport a based `HemisphereChartPrism` in `fatHemisphereTargetInSlice e₀ i`
over `pointClass a₀` across a shared moving base cylinder `(W, V)` to a based
`HemisphereChartPrism` in `fatHemisphereTargetInSlice e i` over `pointClass a`
connecting the terminal ends of two compatible target transport cylinders. -/
theorem exists_fatTargetPrismTransport_atIdentity
    (e₀ : Edge x₀ y₀) (e : Edge x y) (i : ℕ)
    (a₀ : (boundarySlice e₀) _⦋0⦌) (a : (boundarySlice e) _⦋0⦌)
    (w₀ w₀' : Over.mk (pointClass a₀) ⟶ fatHemisphereTargetInSlice e₀ i)
    (P₀ : HemisphereChartPrism w₀ w₀')
    (w₁ w₁' : Over.mk (pointClass a) ⟶ fatHemisphereTargetInSlice e i)
    (W : pEdge ⊗ pInt ⟶ C)
    (V : fatJoin pPt pEdge ⊗ pInt ⟶ C)
    (hV₀ : transportEnd (fatJoin pPt pEdge) SSet.coherentIso.x₀ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) pPt
        (pointClass a₀ ≫ fatBoundaryBaseMap e₀)).val)
    (hV₁ : transportEnd (fatJoin pPt pEdge) SSet.coherentIso.x₁ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) pPt
        (pointClass a ≫ fatBoundaryBaseMap e)).val)
    (A A' : fatJoin pPt (Equator i ⊗ pEdge) ⊗ pInt ⟶ C)
    (B B' : fatJoin pPt (Upper i) ⊗ pInt ⟶ C)
    (hA₀ : transportEnd _ SSet.coherentIso.x₀ ≫ A =
      (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Equator i)) pPt
        (w₀.left ≫ fatTargetUnbased e₀ i ≫ fatTargetEquator e₀ i)).val)
    (hA₀' : transportEnd _ SSet.coherentIso.x₀ ≫ A' =
      (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Equator i)) pPt
        (w₀'.left ≫ fatTargetUnbased e₀ i ≫ fatTargetEquator e₀ i)).val)
    (hA₁ : transportEnd _ SSet.coherentIso.x₁ ≫ A =
      (fatOvercategoryHomEquiv (cylinderDiagram e (Equator i)) pPt
        (w₁.left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i)).val)
    (hA₁' : transportEnd _ SSet.coherentIso.x₁ ≫ A' =
      (fatOvercategoryHomEquiv (cylinderDiagram e (Equator i)) pPt
        (w₁'.left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i)).val)
    (hB₀ : transportEnd _ SSet.coherentIso.x₀ ≫ B =
      (fatOvercategoryHomEquiv (SSet.const y₀ : Upper i ⟶ C) pPt
        (w₀.left ≫ fatTargetUnbased e₀ i ≫ fatTargetUpper e₀ i)).val)
    (hB₀' : transportEnd _ SSet.coherentIso.x₀ ≫ B' =
      (fatOvercategoryHomEquiv (SSet.const y₀ : Upper i ⟶ C) pPt
        (w₀'.left ≫ fatTargetUnbased e₀ i ≫ fatTargetUpper e₀ i)).val)
    (hB₁ : transportEnd _ SSet.coherentIso.x₁ ≫ B =
      (fatOvercategoryHomEquiv (SSet.const y : Upper i ⟶ C) pPt
        (w₁.left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i)).val)
    (hB₁' : transportEnd _ SSet.coherentIso.x₁ ≫ B' =
      (fatOvercategoryHomEquiv (SSet.const y : Upper i ⟶ C) pPt
        (w₁'.left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i)).val)
    (hAj : (fatJoin.map (𝟙 pPt) (equatorLastEdge i) ▷ pInt) ≫ A = V)
    (hAj' : (fatJoin.map (𝟙 pPt) (equatorLastEdge i) ▷ pInt) ≫ A' = V)
    (hBj : (fatJoin.map (𝟙 pPt) (equatorUpper i) ▷ pInt) ≫ B =
      (fatJoin.map (𝟙 pPt) (SSet.ι₁ : Equator i ⟶ Equator i ⊗ pEdge) ▷ pInt) ≫ A)
    (hBj' : (fatJoin.map (𝟙 pPt) (equatorUpper i) ▷ pInt) ≫ B' =
      (fatJoin.map (𝟙 pPt) (SSet.ι₁ : Equator i ⟶ Equator i ⊗ pEdge) ▷ pInt) ≫ A')
    (hAb : (fatJoinInr pPt (Equator i ⊗ pEdge) ▷ pInt) ≫ A =
      (snd (Equator i) pEdge ▷ pInt) ≫ W)
    (hAb' : (fatJoinInr pPt (Equator i ⊗ pEdge) ▷ pInt) ≫ A' =
      (snd (Equator i) pEdge ▷ pInt) ≫ W)
    (hBb : (fatJoinInr pPt (Upper i) ▷ pInt) ≫ B =
      ((SSet.stdSimplex.isTerminalObj₀.from (Upper.{u} i) ≫ stdSimplex.δ (0 : Fin 2)) ▷ pInt) ≫ W)
    (hBb' : (fatJoinInr pPt (Upper i) ▷ pInt) ≫ B' =
      ((SSet.stdSimplex.isTerminalObj₀.from (Upper.{u} i) ≫ stdSimplex.δ (0 : Fin 2)) ▷ pInt) ≫ W) :
    Nonempty (HemisphereChartPrism w₁ w₁') := by
  let K := Equator.{u} i ⊗ pEdge
  let U := Upper.{u} i
  let πJ : pInt.{u} ⟶ pPt.{u} := stdSimplex.isTerminalObj₀.from pInt.{u}
  let ιJ : pInt.{u} ⟶ pPt.{u} ⊗ pInt.{u} := lift πJ (𝟙 pInt.{u})
  have hιJ_end (v : pInt.{u} _⦋0⦌) : (SSet.const v : pPt ⟶ pInt) ≫ ιJ = endInclusion pPt v := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [ιJ]
  let P₀_unb : pInt ⟶ fatHemisphereTarget e₀ i := ιJ ≫ P₀.map ≫ fatTargetUnbased e₀ i
  let A₀_prism := (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Equator i)) pInt
    (P₀_unb ≫ fatTargetEquator e₀ i)).val
  let B₀_prism := (fatOvercategoryHomEquiv (SSet.const y₀ : U ⟶ C) pInt
    (P₀_unb ≫ fatTargetUpper e₀ i)).val
  let V_J : fatJoin pInt pEdge ⊗ pInt ⟶ C := (fatJoin.map πJ (𝟙 pEdge) ▷ pInt) ≫ V
  let : Mono (equatorLastEdge.{u} i) := mono_of_mono_fac (equatorLastEdge_snd i)
  have hP₀_eval : P₀_unb ≫ fatHemisphereTargetEvaluation e₀ i =
      πJ ≫ pointClass a₀ ≫ fatBoundaryBaseMap e₀ := by
    dsimp only [P₀_unb]
    rw [Category.assoc, Category.assoc, show fatTargetUnbased e₀ i ≫
        fatHemisphereTargetEvaluation e₀ i =
        (fatHemisphereTargetInSlice e₀ i).hom ≫ fatBoundaryBaseMap e₀ from pullback.condition,
      ← Category.assoc P₀.map, P₀.base, Category.assoc, ← Category.assoc ιJ]
    exact congrArg (· ≫ pointClass a₀ ≫ fatBoundaryBaseMap e₀)
      (show ιJ ≫ fst pPt pInt = πJ from lift_fst _ _)
  have hA₀_sub : transportEnd (fatJoin pInt pEdge) SSet.coherentIso.x₀ ≫ V_J =
      fatJoin.map (𝟙 pInt) (equatorLastEdge i) ≫ A₀_prism := by
    dsimp only [V_J, A₀_prism]
    rw [transportEnd_natural_assoc, hV₀, ← fatTargetCylinderEvaluation_cone_gen,
      Category.assoc, show P₀_unb ≫ fatTargetEquator e₀ i ≫
        fatCylinderEvaluation e₀ (SSet.const (boundaryLastVertex i)) =
        P₀_unb ≫ fatHemisphereTargetEvaluation e₀ i from rfl, hP₀_eval]
    exact (fatOvercategoryHomEquiv_naturality (SSet.yonedaEquiv.symm e₀.edge) πJ
      (pointClass a₀ ≫ fatBoundaryBaseMap e₀)).symm
  have hA₀_end (v : pInt.{u} _⦋0⦌) (l : Over.mk (pointClass a₀) ⟶ fatHemisphereTargetInSlice e₀ i)
      (hl : endInclusion pPt v ≫ P₀.map = l.left) :
      fatJoin.map (SSet.const v) (𝟙 K) ≫ A₀_prism =
        (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Equator i)) pPt
          (l.left ≫ fatTargetUnbased e₀ i ≫ fatTargetEquator e₀ i)).val := by
    dsimp only [A₀_prism, P₀_unb]
    rw [← fatOvercategoryHomEquiv_naturality, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, hιJ_end, hl, Category.assoc]
  have hB₀_end (v : pInt.{u} _⦋0⦌) (l : Over.mk (pointClass a₀) ⟶ fatHemisphereTargetInSlice e₀ i)
      (hl : endInclusion pPt v ≫ P₀.map = l.left) :
      fatJoin.map (SSet.const v) (𝟙 U) ≫ B₀_prism =
        (fatOvercategoryHomEquiv (SSet.const y₀ : U ⟶ C) pPt
          (l.left ≫ fatTargetUnbased e₀ i ≫ fatTargetUpper e₀ i)).val := by
    dsimp only [B₀_prism, P₀_unb]
    rw [← fatOvercategoryHomEquiv_naturality, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, hιJ_end, hl, Category.assoc]
  have hV_J_end (v : pInt.{u} _⦋0⦌) :
      (fatJoin.map (SSet.const v) (𝟙 pEdge) ▷ pInt) ≫ V_J = V := by
    dsimp only [V_J]
    rw [← comp_whiskerRight_assoc, ← fatJoin.map_comp,
      show SSet.const v ≫ πJ = 𝟙 pPt from stdSimplex.isTerminalObj₀.hom_ext _ _,
      Category.id_comp, fatJoin.map_id, id_whiskerRight, Category.id_comp]
  obtain ⟨Φ_A, hΦA_t₀, hΦA_j, hΦA_u₀, hΦA_u₁⟩ := exists_fatConePrismTransport
    (equatorLastEdge i) A₀_prism ((snd (Equator i) pEdge ▷ pInt) ≫ W) V_J A A'
    hA₀_sub
    (hA₀.trans (hA₀_end _ w₀ P₀.zero).symm)
    (hA₀'.trans (hA₀_end _ w₀' P₀.one).symm)
    hAb hAb'
    (hAj.trans (hV_J_end _).symm)
    (hAj'.trans (hV_J_end _).symm)
  let z : Equator.{u} i ⟶ K := SSet.ι₁
  let V'_J : fatJoin pInt (Equator i) ⊗ pInt ⟶ C :=
    (fatJoin.map (𝟙 pInt) z ▷ pInt) ≫ Φ_A
  have hB₀_sub : transportEnd (fatJoin pInt (Equator i)) SSet.coherentIso.x₀ ≫ V'_J =
      fatJoin.map (𝟙 pInt) (equatorUpper i) ≫ B₀_prism := by
    dsimp only [V'_J]
    rw [transportEnd_natural_assoc, hΦA_t₀]
    have hh : (P₀_unb ≫ fatTargetUpper e₀ i) ≫ equatorUp (y := y₀) i =
        (P₀_unb ≫ fatTargetEquator e₀ i) ≫ fatCylinderTop e₀ (Equator i) := by
      simp only [Category.assoc]
      exact congrArg (P₀_unb ≫ ·) (pullback.condition (f := equatorUp (y := y₀) i)
        (g := fatCylinderTop e₀ (Equator i)))
    have h := congrArg (fun m ↦ (fatOvercategoryHomEquiv (SSet.const y₀ : Equator i ⟶ C) pInt m).val) hh
    simpa only [equatorUp, fatCylinderTop, fatRestrict_probe] using h.symm
  have hV'_end (v : pInt.{u} _⦋0⦌) (endA : fatJoin pPt K ⊗ pInt ⟶ C)
      (hΦ : (fatJoin.map (SSet.const v) (𝟙 K) ▷ pInt) ≫ Φ_A = endA) :
      (fatJoin.map (SSet.const v) (𝟙 (Equator i)) ▷ pInt) ≫ V'_J =
        (fatJoin.map (𝟙 pPt) z ▷ pInt) ≫ endA := by
    dsimp only [V'_J]
    rw [← comp_whiskerRight_assoc, ← fatJoin.map_comp, Category.comp_id, Category.id_comp,
      show fatJoin.map (SSet.const v) z =
        fatJoin.map (𝟙 pPt) z ≫ fatJoin.map (SSet.const v) (𝟙 K) by
          rw [← fatJoin.map_comp, Category.id_comp, Category.comp_id],
      comp_whiskerRight_assoc, hΦ]
  let : Mono (equatorUpper.{u} i) := inferInstance
  obtain ⟨Φ_B, _, hΦB_j, hΦB_u₀, hΦB_u₁⟩ := exists_fatConePrismTransport
    (equatorUpper i) B₀_prism
    (((SSet.stdSimplex.isTerminalObj₀.from U ≫ stdSimplex.δ (0 : Fin 2)) ▷ pInt) ≫ W)
    V'_J B B'
    hB₀_sub
    (hB₀.trans (hB₀_end _ w₀ P₀.zero).symm)
    (hB₀'.trans (hB₀_end _ w₀' P₀.one).symm)
    hBb hBb'
    (hBj.trans (hV'_end _ A hΦA_u₀).symm)
    (hBj'.trans (hV'_end _ A' hΦA_u₁).symm)
  -- Restrict `(Φ_A, Φ_B)` to `t = x₁` to obtain the prism over `pointClass a`
  let A₁_prism := transportEnd (fatJoin pInt K) SSet.coherentIso.x₁ ≫ Φ_A
  let B₁_prism := transportEnd (fatJoin pInt U) SSet.coherentIso.x₁ ≫ Φ_B
  have hA₁_base : fatJoinInr pInt K ≫ A₁_prism = cylinderDiagram e (Equator i) := by
    have hinr : fatJoinInr pInt K =
        fatJoinInr pPt K ≫ fatJoin.map (SSet.const SSet.coherentIso.x₀) (𝟙 K) := by
      rw [fatJoin.inr_map, Category.id_comp]
    dsimp only [A₁_prism]
    rw [hinr, Category.assoc, ← transportEnd_natural_assoc, hΦA_u₀,
      hA₁, (fatOvercategoryHomEquiv _ _ _).property]
  have hB₁_base : fatJoinInr pInt U ≫ B₁_prism = SSet.const y := by
    have hinr : fatJoinInr pInt U =
        fatJoinInr pPt U ≫ fatJoin.map (SSet.const SSet.coherentIso.x₀) (𝟙 U) := by
      rw [fatJoin.inr_map, Category.id_comp]
    dsimp only [B₁_prism]
    rw [hinr, Category.assoc, ← transportEnd_natural_assoc, hΦB_u₀,
      hB₁, (fatOvercategoryHomEquiv _ _ _).property]
  let eq_prism := (fatOvercategoryHomEquiv (cylinderDiagram e (Equator i)) pInt).symm ⟨A₁_prism, hA₁_base⟩
  let up_prism := (fatOvercategoryHomEquiv (SSet.const y : U ⟶ C) pInt).symm ⟨B₁_prism, hB₁_base⟩
  have heq_prism : (fatOvercategoryHomEquiv _ _ eq_prism).val = A₁_prism :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hup_prism : (fatOvercategoryHomEquiv _ _ up_prism).val = B₁_prism :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hcompat : up_prism ≫ equatorUp i = eq_prism ≫ fatCylinderTop e (Equator i) := by
    apply (fatOvercategoryHomEquiv (SSet.const y : Equator i ⟶ C) pInt).injective
    apply Subtype.ext
    rw [equatorUp, fatCylinderTop, fatRestrict_probe, fatRestrict_probe, hup_prism, heq_prism]
    dsimp only [A₁_prism, B₁_prism]
    rw [← transportEnd_natural_assoc, ← transportEnd_natural_assoc, hΦB_j]
  let tgt_prism := pullback.lift up_prism eq_prism hcompat
  have htgt_eval : tgt_prism ≫ fatHemisphereTargetEvaluation e i =
      πJ ≫ pointClass a ≫ fatBoundaryBaseMap e := by
    rw [fatHemisphereTargetEvaluation, ← Category.assoc, pullback.lift_snd]
    apply (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) pInt).injective
    apply Subtype.ext
    rw [fatTargetCylinderEvaluation_cone_gen, heq_prism, fatOvercategoryHomEquiv_naturality, ← hV₁]
    dsimp only [A₁_prism]
    rw [← transportEnd_natural_assoc, hΦA_j]
    dsimp only [V_J]
    rw [transportEnd_natural_assoc]
  let M_slice : pInt ⟶ (fatHemisphereTargetInSlice e i).left :=
    pullback.lift tgt_prism (πJ ≫ pointClass a) (by rw [Category.assoc]; exact htgt_eval)
  have hM_end (v : pInt.{u} _⦋0⦌) (endA : fatJoin pPt K ⊗ pInt ⟶ C)
      (endB : fatJoin pPt U ⊗ pInt ⟶ C)
      (l : Over.mk (pointClass a) ⟶ fatHemisphereTargetInSlice e i)
      (hΦA : (fatJoin.map (SSet.const v) (𝟙 K) ▷ pInt) ≫ Φ_A = endA)
      (hΦB : (fatJoin.map (SSet.const v) (𝟙 U) ▷ pInt) ≫ Φ_B = endB)
      (hlA : transportEnd _ SSet.coherentIso.x₁ ≫ endA =
        (fatOvercategoryHomEquiv (cylinderDiagram e (Equator i)) pPt
          (l.left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i)).val)
      (hlB : transportEnd _ SSet.coherentIso.x₁ ≫ endB =
        (fatOvercategoryHomEquiv (SSet.const y : U ⟶ C) pPt
          (l.left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i)).val) :
      (SSet.const v : pPt ⟶ pInt) ≫ M_slice = l.left := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst]
        apply (fatOvercategoryHomEquiv (SSet.const y : U ⟶ C) pPt).injective
        apply Subtype.ext
        rw [fatOvercategoryHomEquiv_naturality, hup_prism]
        dsimp only [B₁_prism]
        rw [← transportEnd_natural_assoc, hΦB]
        exact hlB
      · rw [Category.assoc, pullback.lift_snd]
        apply (fatOvercategoryHomEquiv (cylinderDiagram e (Equator i)) pPt).injective
        apply Subtype.ext
        rw [fatOvercategoryHomEquiv_naturality, heq_prism]
        dsimp only [A₁_prism]
        rw [← transportEnd_natural_assoc, hΦA]
        exact hlA
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc,
        show (SSet.const v : pPt ⟶ pInt) ≫ πJ = 𝟙 pPt from stdSimplex.isTerminalObj₀.hom_ext _ _,
        Category.id_comp]
      exact (Over.w l).symm
  refine ⟨⟨snd pPt pInt ≫ M_slice, ?_, ?_, ?_⟩⟩
  · change lift (𝟙 pPt) (SSet.const SSet.coherentIso.x₀) ≫ snd pPt pInt ≫ M_slice = w₁.left
    rw [lift_snd_assoc]
    exact hM_end _ A B w₁ hΦA_u₀ hΦB_u₀ hA₁ hB₁
  · change lift (𝟙 pPt) (SSet.const SSet.coherentIso.x₁) ≫ snd pPt pInt ≫ M_slice = w₁'.left
    rw [lift_snd_assoc]
    exact hM_end _ A' B' w₁' hΦA_u₁ hΦB_u₁ hA₁' hB₁'
  · change snd pPt pInt ≫ M_slice ≫ (fatHemisphereTargetInSlice e i).hom = fst pPt pInt ≫ pointClass a
    rw [show M_slice ≫ (fatHemisphereTargetInSlice e i).hom = πJ ≫ pointClass a from
      pullback.lift_snd _ _ _, ← Category.assoc]
    exact congrArg (· ≫ pointClass a) (stdSimplex.isTerminalObj₀.hom_ext _ _)

end FatPrismTransport

section AmbientTargetPrism

open KanSliceBaseChange SplitUniverseQuillen BifibrantSliceMappingComparison
open BifibrantSliceNerve KanAmbientComparison

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory
attribute [local instance] liftedModelCategory

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 3000000 in
/-- From a single retained Cartesian cylinder of `R : CommonKanTriangle f g h`,
transport the strict identity source `s₀` and the constant-upper strict target
probe `w_eq₀` together along the same `(W, V)` for arbitrary degree `i : ℕ`
without terminality: the transported source `s` has final joint cone AND its
literal restriction `s ≫ fatHemisphereRestrictionInSlice e i` is joined by a
`HemisphereChartPrism` over `a` to the transported constant-upper target
point `w_eq₁`. -/
theorem CommonKanTriangle.exists_originalConstantUpperTargetPrism
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) (i : ℕ)
    [(modelObject R.Y).KanComplex] [(modelObject R.Z).KanComplex]
    (F : simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 0))
    (Hc : (slicePullbackCorrespondence (edgeMap R.jX)).Cylinder
      (F ≫ (slicePullbackCorrespondence (edgeMap R.jX)).sourceInclusion)
      (slicePullbackCorrespondence (edgeMap R.jX)).targetInclusion)
    (hHc : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (edgeMap R.jX)).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (J' : nerve (modelObject R.X) ⟶ boundarySlice (triangleEdgeInSlice σ))
    (hJ' : J' ≫ triangleBoundaryProjection σ = ambientSliceChart R.X ≫ typedSlicePullback R.jX F) :
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p := modelMap R.p
    let q := modelMap R.q
    let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) R.target)
    let e₀ := chartArrow CZ (strictSliceNerveEdge (boundaryChartMap p q))
    let e := triangleEdgeInSlice σ
    let a := strictChartVertex J' (strictHemisphereSource p q i)
    let D := pointSlice spaces.{u} z
    let A₀ := universalSource p q i
    let e_ch := strictSliceNerveEdge (boundaryChartMap p q)
    ∃ (m_eq : (strictHemisphereSource p q i).val ⟶ (strictEvaluatedEquator p i).val)
      (a₀ : (boundarySlice e₀) _⦋0⦌)
      (w_eq₀ : Over.mk (pointClass a₀) ⟶ fatHemisphereTargetInSlice e₀ i)
      (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i)
      (w_eq₁ : Over.mk (pointClass a) ⟶ fatHemisphereTargetInSlice e i)
      (U W : (Δ[1] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶ D)
      (V : fatJoin (Δ[0] : SSet.{u+1}) (Δ[1] : SSet.{u+1}) ⊗ coherentIso.{u+1} ⟶ D)
      (A_eq : fatJoin (Δ[0] : SSet.{u+1}) (Equator i ⊗ (Δ[1] : SSet.{u+1})) ⊗ coherentIso.{u+1} ⟶ D)
      (B_eq : fatJoin (Δ[0] : SSet.{u+1}) (Upper i) ⊗ coherentIso.{u+1} ⟶ D),
      let k₁ := fst A₀.val.left (Δ[0] : SSet.{u}) ≫
        (m_eq ≫ (strictTargetComparison p q i :
          (strictEvaluatedEquator p i).val ⟶ (strictHemisphereTarget p q i).val)).left
      let hk₁ : k₁ ≫ strictEquatorBase p q i = fst _ _ ≫ A₀.val.hom := by
        dsimp only [k₁]
        have hw : (m_eq ≫ (strictTargetComparison p q i :
            (strictEvaluatedEquator p i).val ⟶ (strictHemisphereTarget p q i).val)).left ≫
            (strictHemisphereTarget p q i).val.hom = (strictHemisphereSource p q i).val.hom :=
          Over.w (m_eq ≫ (strictTargetComparison p q i :
            (strictEvaluatedEquator p i).val ⟶ (strictHemisphereTarget p q i).val))
        change fst _ _ ≫ ((m_eq ≫ (strictTargetComparison p q i :
          (strictEvaluatedEquator p i).val ⟶ (strictHemisphereTarget p q i).val)).left ≫
          (strictHemisphereTarget p q i).val.hom) ≫ p ≫ q = _
        rw [hw]; rfl
      strictHemisphereLastPoint p q i CZ a₀ ∧
      HomotopyCategory.homMk (strictSliceEdge m_eq) ≫
          HomotopyCategory.homMk (strictTargetInclusionEdge p q i) =
        HomotopyCategory.homMk (strictRestrictionEdge p q i) ∧
      strictEquatorFamily p q i (m_eq ≫ strictTargetComparison p q i).left =
        uncurry (m_eq.left ≫ pullback.fst ((ihom (Equator i)).map p)
          (constantFamily (Equator i) (modelObject R.Y))) ∧
      strictUpperFamily p q i (m_eq ≫ strictTargetComparison p q i).left =
        snd (Upper i) (strictHemisphereSource p q i).val.left ≫
          m_eq.left ≫ normalizedBase p (Equator i) ∧
      w_eq₀.left ≫ fatTargetUnbased e₀ i ≫ fatTargetEquator e₀ i =
        coherentLiftClassifier (A := A₀) CZ e_ch
          ((pointRelabel ▷ Equator.{u+1} i) ≫
            liftEnrichedFamily (equatorUniverseIso i)
              (strictEquatorEnriched p q A₀ i k₁ hk₁)) ∧
      w_eq₀.left ≫ fatTargetUnbased e₀ i ≫ fatTargetUpper e₀ i =
        coherentFamilyClassifier (A := A₀) (C := midBoundaryObj q) CZ
          ((pointRelabel ▷ Upper.{u+1} i) ≫
            liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋i+1⦌)
              (strictUpperEnriched p q A₀ i k₁ hk₁)) ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd e i a s)) ∧
      Nonempty (HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice e i) w_eq₁) ∧
      ((Δ[1] : SSet.{u+1}) ◁ coherentIsoBackward) ≫ U ≫
          simplicialOvercategoryProjection (pointClass z) =
        replacementSquareOf R.jX Hc
          (pointClass (sliceVertex (strictHemisphereSource p q i)) ≫ ambientSliceChart R.X) ∧
      (stdSimplex.δ (0 : Fin 2) ▷ coherentIso.{u+1}) ≫ U =
        (stdSimplex.δ (1 : Fin 2) ▷ coherentIso.{u+1}) ≫ W ∧
      (fatJoinInr _ _ ▷ coherentIso.{u+1}) ≫ V = W ∧
      transportEnd _ coherentIso.x₀ ≫ V =
        (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) _
          (pointClass a₀ ≫ fatBoundaryBaseMap e₀)).val ∧
      transportEnd _ coherentIso.x₁ ≫ V =
        (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) _
          (pointClass a ≫ fatBoundaryBaseMap e)).val ∧
      (fatJoin.map (𝟙 _) (equatorLastEdge i) ▷ coherentIso.{u+1}) ≫ A_eq = V ∧
      (fatJoin.map (𝟙 _) (equatorUpper i) ▷ coherentIso.{u+1}) ≫ B_eq =
        (fatJoin.map (𝟙 _) (SSet.ι₁ : Equator i ⟶ Equator i ⊗ (Δ[1] : SSet.{u+1})) ▷
          coherentIso.{u+1}) ≫ A_eq ∧
      (fatJoinInr _ _ ▷ coherentIso.{u+1}) ≫ A_eq =
        (snd (Equator i) _ ▷ coherentIso.{u+1}) ≫ W ∧
      (fatJoinInr _ (Upper i) ▷ coherentIso.{u+1}) ≫ B_eq =
        ((SSet.stdSimplex.isTerminalObj₀.from (Upper.{u+1} i) ≫ stdSimplex.δ (0 : Fin 2)) ▷
          coherentIso.{u+1}) ≫ W ∧
      transportEnd _ coherentIso.x₀ ≫ A_eq =
        (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Equator i)) _
          (w_eq₀.left ≫ fatTargetUnbased e₀ i ≫ fatTargetEquator e₀ i)).val ∧
      transportEnd _ coherentIso.x₀ ≫ B_eq =
        (fatOvercategoryHomEquiv _ _
          (w_eq₀.left ≫ fatTargetUnbased e₀ i ≫ fatTargetUpper e₀ i)).val ∧
      transportEnd _ coherentIso.x₁ ≫ A_eq =
        (fatOvercategoryHomEquiv (cylinderDiagram e (Equator i)) _
          (w_eq₁.left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i)).val ∧
      transportEnd _ coherentIso.x₁ ≫ B_eq =
        (fatOvercategoryHomEquiv _ _
          (w_eq₁.left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i)).val := by
  intro hp hq p q CZ e₀ e a D A₀ e_ch
  obtain ⟨m_eq, a₀, s₀, w_eq₀, ha₀, hclass, hEqFam, hUpFam, hw₀Eq, hw₀Up, _, _, hs₀Sph, ⟨P₀⟩⟩ :=
    exists_strictTargetPrism_inInitialSlice p q CZ i
  have hs₀_eval : (s₀.left ≫ fatSourceUnbased e₀ i) ≫ fatHemisphereSourceEvaluation e₀ i =
      pointClass a₀ ≫ fatBoundaryBaseMap e₀ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ fatBoundaryBaseMap e₀) (Over.w s₀)
  have hw₀_eval : (w_eq₀.left ≫ fatTargetUnbased e₀ i) ≫ fatHemisphereTargetEvaluation e₀ i =
      pointClass a₀ ≫ fatBoundaryBaseMap e₀ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ fatBoundaryBaseMap e₀) (Over.w w_eq₀)
  obtain ⟨U, W, hUπ, _, hUW, hU₀, hU₁, hW₀, hW₁⟩ :=
    R.exists_originalHemisphereFirstEdgeCylinder_retained σ i F Hc hHc J' hJ' a₀ ha₀
  obtain ⟨T, ht₀, ht₁, htU, htW⟩ := exists_lastVertexTriangleTransport U W hUW
    (nativeLastTriangle e₀ a₀) (nativeLastTriangle e a) hU₀ hU₁ hW₀ hW₁
  let V := (fatLastTriangle ▷ coherentIso.{u+1}) ≫ T
  have hVbase : (fatJoinInr _ _ ▷ coherentIso.{u+1}) ≫ V = W := by
    dsimp only [V]
    rw [← comp_whiskerRight_assoc, fatLastTriangle_inr, htW]
  have h₀ := fatBoundaryBaseMap_identity_triangle e₀ a₀
  have h₁ := fatBoundaryBaseMap_identity_triangle e a
  have hV₀_pt : transportEnd _ coherentIso.x₀ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) _
        (pointClass a₀ ≫ fatBoundaryBaseMap e₀)).val := by
    dsimp only [V]
    rw [transportEnd_natural_assoc, ht₀, h₀.2]
  have hV₁_pt : transportEnd _ coherentIso.x₁ ≫ V =
      (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) _
        (pointClass a ≫ fatBoundaryBaseMap e)).val := by
    dsimp only [V]
    rw [transportEnd_natural_assoc, ht₁, h₁.2]
  obtain ⟨H, G, s, H₀, G₀, Hj, Gj, Hb, Gb, H₁, G₁, _, hrestEq, hrestUp⟩ :=
    exists_fatHemisphereTransport_atIdentity_retained e₀ e i (s₀.left ≫ fatSourceUnbased e₀ i) a
      W (hW₀.trans h₀.1) (hW₁.trans h₁.1) V hVbase (hV₀_pt.trans (by rw [hs₀_eval])) hV₁_pt
  -- Joint-cone finality for this exact `s`
  have hCZ : categoricalEquivalences CZ := categoricalEquivalences.comp_mem _ _
    (ambientSliceChart_equivalence R.Z) (categoricalEquivalences.of_isIso _)
  have hGstart : transportEnd _ coherentIso.x₀ ≫ G =
      coherentFamilyCone (A := A₀) (C := midBoundaryObj q) CZ
        ((pointRelabel ▷ Sphere.{u+1} i) ≫ liftEnrichedFamily (equatorUniverseIso (i + 1))
          (strictSphereEnriched p q A₀ i (fst A₀.val.left (Δ[0] : SSet.{u})) rfl)) := by
    rw [G₀, Category.assoc, hs₀Sph]
    dsimp only [coherentFamilyClassifier]
    rw [Equiv.apply_symm_apply]
  have hs_final : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd e i a s)) :=
    jointEnd_final e i a s (jointRestriction_trivial_of_retained i CZ p q hCZ e
      a₀ ha₀ a s G T (retainedSphereCylinder_lastVertex i V H G Hj Gj) hGstart ht₀ G₁.symm ht₁)
  -- Restrict `(H, G)` to target transport cylinders `(A_res, B_res)` for `s ≫ fatHemisphereRestrictionInSlice e i`
  let A_res := (fatJoin.map (𝟙 _) (equatorLower i ▷ (Δ[1] : SSet.{u+1})) ▷ coherentIso.{u+1}) ≫ H
  let B_res := (fatJoin.map (𝟙 _) (upperSphere i) ▷ coherentIso.{u+1}) ≫ G
  have hAres₀ : transportEnd _ coherentIso.x₀ ≫ A_res =
      (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Equator i)) _
        ((s₀ ≫ fatHemisphereRestrictionInSlice e₀ i).left ≫
          fatTargetUnbased e₀ i ≫ fatTargetEquator e₀ i)).val := by
    dsimp only [A_res]
    rw [transportEnd_natural_assoc, H₀]
    change fatJoin.map (𝟙 _) (equatorLower i ▷ _) ≫
        (fatOvercategoryHomEquiv _ _ ((s₀.left ≫ fatSourceUnbased e₀ i) ≫ fatSourceLower e₀ i)).val = _
    rw [← fatRestrict_probe (equatorLower i ▷ _) (cylinderDiagram_map e₀ (equatorLower i))]
    congr 2
    have hfat : (fatHemisphereRestrictionInSlice e₀ i).left ≫ fatTargetUnbased e₀ i =
        fatSourceUnbased e₀ i ≫ fatHemisphereRestriction e₀ i := pullback.lift_fst _ _ _
    simp only [Over.comp_left, Category.assoc]
    rw [reassoc_of% hfat, fatHemisphereRestriction, fatTargetEquator, pullback.lift_snd]
  have hBres₀ : transportEnd _ coherentIso.x₀ ≫ B_res =
      (fatOvercategoryHomEquiv (SSet.const _ : Upper i ⟶ D) _
        ((s₀ ≫ fatHemisphereRestrictionInSlice e₀ i).left ≫
          fatTargetUnbased e₀ i ≫ fatTargetUpper e₀ i)).val := by
    dsimp only [B_res]
    rw [transportEnd_natural_assoc, G₀]
    change fatJoin.map (𝟙 _) (upperSphere i) ≫
        (fatOvercategoryHomEquiv _ _ ((s₀.left ≫ fatSourceUnbased e₀ i) ≫ fatSourceSphere e₀ i)).val = _
    rw [← fatRestrict_probe (upperSphere i) (SSet.comp_const _ _)]
    congr 2
    have hfat : (fatHemisphereRestrictionInSlice e₀ i).left ≫ fatTargetUnbased e₀ i =
        fatSourceUnbased e₀ i ≫ fatHemisphereRestriction e₀ i := pullback.lift_fst _ _ _
    simp only [Over.comp_left, Category.assoc]
    rw [reassoc_of% hfat, fatHemisphereRestriction, fatTargetUpper, pullback.lift_fst]
  have hAres₁ : transportEnd _ coherentIso.x₁ ≫ A_res =
      (fatOvercategoryHomEquiv (cylinderDiagram e (Equator i)) _
        ((s ≫ fatHemisphereRestrictionInSlice e i).left ≫
          fatTargetUnbased e i ≫ fatTargetEquator e i)).val := by
    dsimp only [A_res]
    rw [transportEnd_natural_assoc, ← H₁, hrestEq, fatCylinderRestrict, fatRestrict_probe]
    rfl
  have hBres₁ : transportEnd _ coherentIso.x₁ ≫ B_res =
      (fatOvercategoryHomEquiv (SSet.const _ : Upper i ⟶ D) _
        ((s ≫ fatHemisphereRestrictionInSlice e i).left ≫
          fatTargetUnbased e i ≫ fatTargetUpper e i)).val := by
    dsimp only [B_res]
    rw [transportEnd_natural_assoc, ← G₁, hrestUp, sphereUp, fatRestrict_probe]
    rfl
  have hAres_j : (fatJoin.map (𝟙 _) (equatorLastEdge i) ▷ coherentIso.{u+1}) ≫ A_res = V := by
    dsimp only [A_res]
    rw [← comp_whiskerRight_assoc, ← fatJoin.map_comp, Category.id_comp]
    have he : equatorLastEdge.{u+1} i ≫ (equatorLower i ▷ (Δ[1] : SSet.{u+1})) = lowerLastEdge i := by
      simp [equatorLastEdge, lowerLastEdge]
    rw [he]
    exact Hj
  have hBres_j : (fatJoin.map (𝟙 _) (equatorUpper i) ▷ coherentIso.{u+1}) ≫ B_res =
      (fatJoin.map (𝟙 _) (SSet.ι₁ : Equator i ⟶ Equator i ⊗ (Δ[1] : SSet.{u+1})) ▷
        coherentIso.{u+1}) ≫ A_res := by
    dsimp only [A_res, B_res]
    rw [← comp_whiskerRight_assoc, ← fatJoin.map_comp, Category.id_comp,
      ← (isPushout_hemispheres i).w,
      show fatJoin.map (𝟙 _) (equatorLower i ≫ lowerSphere i) =
        fatJoin.map (𝟙 _) (equatorLower i) ≫ fatJoin.map (𝟙 _) (lowerSphere i) by
          rw [← fatJoin.map_comp, Category.id_comp],
      comp_whiskerRight_assoc, Gj, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
      ← fatJoin.map_comp, ← fatJoin.map_comp, Category.id_comp]
    exact congrArg (fun m ↦ (fatJoin.map (𝟙 _) m ▷ coherentIso.{u+1}) ≫ H)
      (SSet.ι₁_comp (equatorLower i)).symm
  have hAres_b : (fatJoinInr _ (Equator i ⊗ (Δ[1] : SSet.{u+1})) ▷ coherentIso.{u+1}) ≫ A_res =
      (snd (Equator i) _ ▷ coherentIso.{u+1}) ≫ W := by
    dsimp only [A_res]
    rw [← comp_whiskerRight_assoc, fatJoin.inr_map, comp_whiskerRight_assoc, Hb,
      ← comp_whiskerRight_assoc, whiskerRight_snd]
  have hBres_b : (fatJoinInr _ (Upper i) ▷ coherentIso.{u+1}) ≫ B_res =
      ((SSet.stdSimplex.isTerminalObj₀.from (Upper.{u+1} i) ≫ stdSimplex.δ (0 : Fin 2)) ▷
        coherentIso.{u+1}) ≫ W := by
    dsimp only [B_res]
    rw [← comp_whiskerRight_assoc, fatJoin.inr_map, comp_whiskerRight_assoc, Gb,
      ← comp_whiskerRight_assoc, ← Category.assoc]
    congr 2
  -- Transport `w_eq₀` along the exact same `(W, V)` retaining base equations
  obtain ⟨A_eq, B_eq, hAeq₀, hBeq₀, hAeq_j, hBeq_j, hAeq_b, hBeq_b⟩ :=
    exists_fatTargetTransport e₀ i (w_eq₀.left ≫ fatTargetUnbased e₀ i) W
      (hW₀.trans h₀.1) V hVbase (hV₀_pt.trans (by rw [hw₀_eval]))
  let A_eq₁ := transportEnd _ coherentIso.x₁ ≫ A_eq
  let B_eq₁ := transportEnd _ coherentIso.x₁ ≫ B_eq
  have hAeq₁_b : fatJoinInr _ _ ≫ A_eq₁ = cylinderDiagram e (Equator i) := by
    dsimp only [A_eq₁]
    rw [← transportEnd_natural_assoc, hAeq_b, transportEnd_natural_assoc, hW₁.trans h₁.1]; rfl
  have hBeq₁_b : fatJoinInr _ _ ≫ B_eq₁ = SSet.const (overcategoryVertex g) := by
    dsimp only [B_eq₁]
    rw [← transportEnd_natural_assoc, hBeq_b, transportEnd_natural_assoc, hW₁.trans h₁.1,
      Category.assoc, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  let eq₁ := (fatOvercategoryHomEquiv (cylinderDiagram e (Equator i)) _).symm ⟨A_eq₁, hAeq₁_b⟩
  let up₁ := (fatOvercategoryHomEquiv (SSet.const (overcategoryVertex g) : Upper i ⟶ D) _).symm
    ⟨B_eq₁, hBeq₁_b⟩
  have heq₁ : (fatOvercategoryHomEquiv _ _ eq₁).val = A_eq₁ :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hup₁ : (fatOvercategoryHomEquiv _ _ up₁).val = B_eq₁ :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hcompat₁ : up₁ ≫ equatorUp i = eq₁ ≫ fatCylinderTop e (Equator i) := by
    apply (fatOvercategoryHomEquiv (SSet.const (overcategoryVertex g) : Equator i ⟶ D) _).injective
    apply Subtype.ext
    rw [equatorUp, fatCylinderTop, fatRestrict_probe, fatRestrict_probe, hup₁, heq₁]
    dsimp only [A_eq₁, B_eq₁]
    rw [← transportEnd_natural_assoc, ← transportEnd_natural_assoc, hBeq_j]
  have heval₁ : eq₁ ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i)) =
      pointClass a ≫ fatBoundaryBaseMap e := by
    apply (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) _).injective
    apply Subtype.ext
    rw [fatTargetCylinderEvaluation_cone_gen, heq₁, ← hV₁_pt]
    dsimp only [A_eq₁]
    rw [← transportEnd_natural_assoc, hAeq_j]
  let tgt₁ := pullback.lift up₁ eq₁ hcompat₁
  have htgt₁ : tgt₁ ≫ fatHemisphereTargetEvaluation e i = pointClass a ≫ fatBoundaryBaseMap e := by
    rw [fatHemisphereTargetEvaluation, ← Category.assoc, pullback.lift_snd]
    exact heval₁
  let w_eq₁ := liftToClassifierPullback (fatBoundaryBaseMap e) (Over.mk (pointClass a))
    (Over.mk (fatHemisphereTargetEvaluation e i)) tgt₁ htgt₁
  have hAeq₁ : transportEnd _ coherentIso.x₁ ≫ A_eq =
      (fatOvercategoryHomEquiv (cylinderDiagram e (Equator i)) _
        (w_eq₁.left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i)).val := by
    change A_eq₁ = (fatOvercategoryHomEquiv _ _
      (pullback.lift tgt₁ (pointClass a) htgt₁ ≫ pullback.fst _ _ ≫ pullback.snd _ _)).val
    rw [pullback.lift_fst_assoc, pullback.lift_snd]
    exact heq₁.symm
  have hBeq₁ : transportEnd _ coherentIso.x₁ ≫ B_eq =
      (fatOvercategoryHomEquiv (SSet.const (overcategoryVertex g) : Upper i ⟶ D) _
        (w_eq₁.left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i)).val := by
    change B_eq₁ = (fatOvercategoryHomEquiv _ _
      (pullback.lift tgt₁ (pointClass a) htgt₁ ≫ pullback.fst _ _ ≫ pullback.fst _ _)).val
    rw [pullback.lift_fst_assoc, pullback.lift_fst]
    exact hup₁.symm
  have hprism₁ : Nonempty (HemisphereChartPrism (s ≫ fatHemisphereRestrictionInSlice e i) w_eq₁) :=
    exists_fatTargetPrismTransport_atIdentity e₀ e i a₀ a
      (s₀ ≫ fatHemisphereRestrictionInSlice e₀ i) w_eq₀ P₀
      (s ≫ fatHemisphereRestrictionInSlice e i) w_eq₁ W V hV₀_pt hV₁_pt
      A_res A_eq B_res B_eq hAres₀ hAeq₀ hAres₁ hAeq₁ hBres₀ hBeq₀ hBres₁ hBeq₁
      hAres_j hAeq_j hBres_j hBeq_j hAres_b hAeq_b hBres_b hBeq_b
  exact ⟨m_eq, a₀, w_eq₀, s, w_eq₁, U, W, V, A_eq, B_eq, ha₀, hclass, hEqFam, hUpFam,
    hw₀Eq, hw₀Up, hs_final, hprism₁, hUπ, hUW, hVbase, hV₀_pt, hV₁_pt, hAeq_j, hBeq_j,
    hAeq_b, hBeq_b, hAeq₀, hBeq₀, hAeq₁, hBeq₁⟩

end AmbientTargetPrism

end

end HigherToposTheory.RelativeHomotopyBoundary
