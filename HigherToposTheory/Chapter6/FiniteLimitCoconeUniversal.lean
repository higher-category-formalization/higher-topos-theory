module

public import HigherToposTheory.Chapter6.FiniteLimitConeFiberSelection
import all HigherToposTheory.Chapter6.FiniteLimitConeFiberSelection
import all HigherToposTheory.Chapter6.FiniteLimitCompletionSelectedFibers
import all HigherToposTheory.Chapter6.FiniteLimitCompletionEdgeFibers
import HigherToposTheory.Chapter6.UniversalColimitsLocalization

/-!
# The original mapping-space criterion for the completed cocone

The interval recording the completion functor compares the strict fibers
of the ambient colimit and the completed left-exact cocone.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.FiniteLimitColimit

noncomputable section

private abbrev WE := simplicialGeometricWeakEquivalences.{u}

private instance : WE.{u}.HasTwoOutOfThreeProperty := by
  change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

set_option maxHeartbeats 700000 in
private theorem geometricWeakEquivalence_selectedCoconeRestriction
    {X A B E V C D : SSet.{u}}
    (f₀ : X ⟶ A) (f₁ : X ⟶ B) (f : X ⟶ E) (r₀ : A ⟶ V) (r₁ : B ⟶ V)
    (a₀ : A ⟶ C) (a₁ : B ⟶ D) (e₀ : E ⟶ C) (e₁ : E ⟶ D)
    (Q : C.Subcomplex) (P : D.Subcomplex) (V' : V.Subcomplex) (B' : B.Subcomplex)
    (h₀ : f₀ ≫ a₀ = f ≫ e₀) (h₁ : f₁ ≫ a₁ = f ≫ e₁)
    (hr : f₀ ≫ r₀ = f₁ ≫ r₁)
    (ha : V'.preimage r₀ = Q.preimage a₀) (hb : B' = P.preimage a₁)
    (hr₁ : B' ≤ V'.preimage r₁) (he : P.preimage e₁ ≤ Q.preimage e₀)
    (hₐ : WE (fiberPreimageMap a₀ Q))
    (hₑ : WE (subcomplexRestriction e₀ (P.preimage e₁) Q he))
    (hf : trivialKanFibrations f) (hf₁ : trivialKanFibrations f₁)
    (hr₀ : trivialKanFibrations r₀) :
    WE (subcomplexRestriction r₁ B' V' hr₁) := by
  let X' := B'.preimage f₁
  let E' := P.preimage e₁
  let A' := V'.preimage r₀
  have hX : X' = E'.preimage f := by
    change B'.preimage f₁ = (P.preimage e₁).preimage f
    rw [hb, ← Subcomplex.preimage_comp, ← Subcomplex.preimage_comp, h₁]
  have hX₀ : X' ≤ A'.preimage f₀ := by
    change X' ≤ (V'.preimage r₀).preimage f₀
    rw [ha, ← Subcomplex.preimage_comp, h₀, Subcomplex.preimage_comp, hX]
    exact fun n x hx ↦ he n hx
  let l₀ := subcomplexRestriction f₀ X' A' hX₀
  let l₁ := fiberPreimageMap f₁ B'
  let lE := (Subcomplex.eqToIso hX).hom ≫ fiberPreimageMap f E'
  let k₀ := (Subcomplex.eqToIso ha).hom ≫ fiberPreimageMap a₀ Q
  let kE := subcomplexRestriction e₀ E' Q he
  have hk₀ : k₀ ≫ Q.ι = A'.ι ≫ a₀ := by
    simp only [k₀, Category.assoc, fiberPreimageMap_ι, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι_assoc]
    rfl
  have hlE : lE ≫ E'.ι = X'.ι ≫ f := by
    simp only [lE, Category.assoc, fiberPreimageMap_ι, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι_assoc]
  have hl₀ : l₀ ≫ A'.ι = X'.ι ≫ f₀ := subcomplexRestriction_ι _ _ _ _
  have hl₁ : l₁ ≫ B'.ι = X'.ι ≫ f₁ := fiberPreimageMap_ι _ _
  have hkE : kE ≫ Q.ι = E'.ι ≫ e₀ := subcomplexRestriction_ι _ _ _ _
  have hEq₀ : l₀ ≫ k₀ = lE ≫ kE := by
    apply (cancel_mono Q.ι).1
    rw [Category.assoc l₀, hk₀, ← Category.assoc l₀, hl₀, Category.assoc X'.ι,
      h₀, Category.assoc lE, hkE, ← Category.assoc lE, hlE, Category.assoc X'.ι]
  have hEq₁ : l₀ ≫ fiberPreimageMap r₀ V' = l₁ ≫ subcomplexRestriction r₁ B' V' hr₁ := by
    apply (cancel_mono V'.ι).1
    rw [Category.assoc l₀, fiberPreimageMap_ι, ← Category.assoc l₀, hl₀, Category.assoc X'.ι,
      hr, Category.assoc l₁, subcomplexRestriction_ι, ← Category.assoc l₁, hl₁, Category.assoc X'.ι]
  have hk₀We : WE k₀ := WE.comp_mem _ _ (MorphismProperty.of_isIso _ _) hₐ
  have hlEWe : WE lE := WE.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (trivialKanFibrations_fiberPreimageMap f E' hf))
  have hl₀We : WE l₀ := WE.of_postcomp _ _ hk₀We (hEq₀ ▸ WE.comp_mem _ _ hlEWe hₑ)
  have hl₁We : WE l₁ := simplicialGeometricWeakEquivalences_of_trivialKanFibrations
    (trivialKanFibrations_fiberPreimageMap f₁ B' hf₁)
  exact WE.of_precomp _ _ hl₁We (hEq₁ ▸ WE.comp_mem _ _ hl₀We
    (simplicialGeometricWeakEquivalences_of_trivialKanFibrations
      (trivialKanFibrations_fiberPreimageMap r₀ V' hr₀)))

private theorem trivialKanFibrations_ambientColimitRestriction {J X : SSet.{u}}
    (c : simplicialRightCone J ⟶ X) (hc : IsColimitDiagram c) (r : J ⟶ X)
    (hr : simplicialRightConeDiagram.app J ≫ c = r) (y : (Δ[0] : SSet.{u}) ⟶ X) :
    trivialKanFibrations (restrictFiber c (simplicialRightConeDiagram.app J) hr y) := by
  subst r
  have h := (isColimitDiagram_iff_trivialKanFibrations_coneRestriction c).1 hc
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h ⊢
  exact (monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_simplicialUndercategoryFiberRestrict c (simplicialRightConeDiagram.app J) y).flip h


private theorem restrictFiber_congrShape {A K X : SSet.{u}} (t : K ⟶ X)
    {i j : A ⟶ K} (h : i = j) {r : A ⟶ X} (hi : i ≫ t = r) (hj : j ≫ t = r)
    (y : (Δ[0] : SSet.{u}) ⟶ X) :
    restrictFiber t i hi y = restrictFiber t j hj y := by
  subst j
  rfl

private theorem intervalApexRestriction_comm {J X : SSet.{u}}
    (t : simplicialJoin J (Δ[1] : SSet.{u}) ⟶ X) (i : Fin 2)
    {b : simplicialRightCone J ⟶ X} (hb : joinIntervalConeInclusion J i ≫ t = b)
    {a : (Δ[1] : SSet.{u}) ⟶ X} (ha : simplicialJoinInr J Δ[1] ≫ t = a)
    {z : (Δ[0] : SSet.{u}) ⟶ X}
    (hz₀ : simplicialRightConePoint.app J ≫ b = z) (hz₁ : edgeEndpoint i ≫ a = z)
    (y : (Δ[0] : SSet.{u}) ⟶ X) :
    restrictFiber t (joinIntervalConeInclusion J i) hb y ≫
      restrictFiber b (simplicialRightConePoint.app J) hz₀ y =
    restrictFiber t (simplicialJoinInr J Δ[1]) ha y ≫ restrictFiber a (edgeEndpoint i) hz₁ y := by
  have h : simplicialRightConePoint.app J ≫ joinIntervalConeInclusion J i =
      edgeEndpoint i ≫ simplicialJoinInr J Δ[1] := by
    change LeanFormalizations.Quasicategories.simplicialJoinInr J Δ[0] ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 J ×ₘ stdSimplex.δ i.rev) = _
    rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, edgeEndpoint_eq_δ]
    rfl
  rw [restrictFiber_comp, restrictFiber_comp]
  exact restrictFiber_congrShape t h _ _ y

private theorem intervalBaseRestriction_comm {J X : SSet.{u}}
    (t : simplicialJoin J (Δ[1] : SSet.{u}) ⟶ X)
    {c d : simplicialRightCone J ⟶ X}
    (h₀ : joinIntervalConeInclusion J 0 ≫ t = c) (h₁ : joinIntervalConeInclusion J 1 ≫ t = d)
    {p : J ⟶ X} (hc : simplicialRightConeDiagram.app J ≫ c = p)
    (hd : simplicialRightConeDiagram.app J ≫ d = p) (y : (Δ[0] : SSet.{u}) ⟶ X) :
    restrictFiber t (joinIntervalConeInclusion J 0) h₀ y ≫
      restrictFiber c (simplicialRightConeDiagram.app J) hc y =
    restrictFiber t (joinIntervalConeInclusion J 1) h₁ y ≫
      restrictFiber d (simplicialRightConeDiagram.app J) hd y := by
  rw [restrictFiber_comp, restrictFiber_comp]
  have h : simplicialRightConeDiagram.app J ≫ joinIntervalConeInclusion J 0 =
      simplicialRightConeDiagram.app J ≫ joinIntervalConeInclusion J 1 :=
    (joinIntervalConeInclusion_base J 0).trans (joinIntervalConeInclusion_base J 1).symm
  exact restrictFiber_congrShape t h _ _ y

private theorem ambientLexFiberInclusion_naturality {J K : SSet.{u+1}}
    (q : K ⟶ catLex) (j : J ⟶ K) {p : J ⟶ catLex} (hj : j ≫ q = p)
    (y : (Δ[0] : SSet.{u+1}) ⟶ catLex) {w : (Δ[0] : SSet.{u+1}) ⟶ catInfinity.{u}}
    (hy : y ≫ catInfinityLex.{u}.ι = w) :
    restrictFiber q j hj y ≫ ambientLexFiberInclusion p y hy =
      ambientLexFiberInclusion q y hy ≫ restrictFiber (q ≫ catInfinityLex.{u}.ι) j
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ catInfinityLex.{u}.ι) hj)) w := by
  apply (simplicialUndercategoryFiberHomEquiv (p ≫ catInfinityLex.{u}.ι) w _).injective
  apply Subtype.ext
  change fiberCone _ _ _ = fiberCone _ _ _
  have hq := fiberCone_ambientLexFiberInclusion q y hy (𝟙 (simplicialUndercategoryFiber q y))
  have hp := fiberCone_restrict q j hj y (𝟙 (simplicialUndercategoryFiber q y))
  rw [Category.id_comp] at hq hp
  rw [fiberCone_ambientLexFiberInclusion, fiberCone_restrict, hq, hp, Category.assoc]

private def ambientLexFiberIso {J : SSet.{u+1}} (p : J ⟶ catLex)
    (y : (Δ[0] : SSet.{u+1}) ⟶ catLex) {w : (Δ[0] : SSet.{u+1}) ⟶ catInfinity.{u}}
    (hy : y ≫ catInfinityLex.{u}.ι = w) :
    simplicialUndercategoryFiber p y ≅ (fullVertexImage (ambientLexFiberInclusion p y hy)).toSSet :=
  asIso (Subcomplex.toRange (ambientLexFiberInclusion p y hy)) ≪≫
    Subcomplex.eqToIso (range_ambientLexFiberInclusion p y hy)

@[reassoc]
private theorem ambientLexFiberIso_hom_ι {J : SSet.{u+1}} (p : J ⟶ catLex)
    (y : (Δ[0] : SSet.{u+1}) ⟶ catLex) {w : (Δ[0] : SSet.{u+1}) ⟶ catInfinity.{u}}
    (hy : y ≫ catInfinityLex.{u}.ι = w) :
    (ambientLexFiberIso p y hy).hom ≫ (fullVertexImage (ambientLexFiberInclusion p y hy)).ι =
      ambientLexFiberInclusion p y hy := by
  unfold ambientLexFiberIso
  rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
  exact Subcomplex.toRange_ι _

set_option maxHeartbeats 1500000 in
/-- The literal completed cone is colimiting. The inputs are the original
ambient colimit, the actual interval of completion, and the source
completion's prescribed equivalence on full functor subcategories. -/
theorem isColimitDiagram_completedCocone {J : SSet.{u+1}} {p : J ⟶ catLex} (c : AmbientColimit p)
    (q : simplicialRightCone J ⟶ catLex) (hq : simplicialRightConeDiagram.app J ≫ q = p)
    (F : (coconeApex c.cocone).val ⟶ (coconeApex (q ≫ catInfinityLex.{u}.ι)).val)
    (t : simplicialJoin J (Δ[1] : SSet.{u+1}) ⟶ catInfinity.{u})
    (ht₀ : joinIntervalConeInclusion J 0 ≫ t = c.cocone)
    (ht₁ : joinIntervalConeInclusion J 1 ≫ t = q ≫ catInfinityLex.{u}.ι)
    (htApex : simplicialJoinInr J Δ[1] ≫ t = completionEdge F)
    (hLegs : ∀ j, PreservesFiniteLimitDiagrams (coconeLegFunctor c.cocone j ≫ F))
    (hCompletion : ∀ (E : SSet.{u}) [E.Quasicategory] (_ : AdmitsFiniteColimits E.op),
      categoricalEquivalences (restrictFunctors (E := E) F (P := PreservesFiniteLimitDiagrams)
        (Q := fun G ↦ ∀ j, PreservesFiniteLimitDiagrams (coconeLegFunctor c.cocone j ≫ G))
        (fun G hG j ↦ (Category.assoc (coconeLegFunctor c.cocone j) F G) ▸ (hLegs j).comp hG))) :
    IsColimitDiagram q := by
  apply (isColimitDiagram_iff_coneFiberRestriction q).2
  intro y₀
  let y : (Δ[0] : SSet.{u+1}) ⟶ catLex := SSet.const y₀
  let E := catInfinity.vertexEquiv (catInfinityLex.{u}.ι.app _ y₀)
  let w : (Δ[0] : SSet.{u+1}) ⟶ catInfinity.{u} := SSet.const (catInfinity.vertexEquiv.symm E)
  have hy : y ≫ catInfinityLex.{u}.ι = w := by
    dsimp only [y, w, E]
    rw [SSet.const_comp, Equiv.symm_apply_apply]
  let c₀ := c.cocone
  let d := q ≫ catInfinityLex.{u}.ι
  let hd : simplicialRightConeDiagram.app J ≫ d = p ≫ catInfinityLex.{u}.ι :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ catInfinityLex.{u}.ι) hq)
  let C := coconeApex c₀
  let D := coconeApex d
  let r₀ := restrictFiber c₀ (simplicialRightConeDiagram.app J) c.diagram w
  let r₁ := restrictFiber d (simplicialRightConeDiagram.app J) hd w
  let f₀ := restrictFiber t (joinIntervalConeInclusion J 0) ht₀ w
  let f₁ := restrictFiber t (joinIntervalConeInclusion J 1) ht₁ w
  let f := restrictFiber t (simplicialJoinInr J Δ[1]) htApex w
  let a₀ := coneApexCylinderMap c₀ E
  let a₁ := coneApexCylinderMap d E
  let e₀ := thinCompletionSource F E
  let e₁ := thinCompletionTarget F E
  let Q := catCylinderSelection C E (stagewiseExact c₀ E) (stagewiseExact_homotopyInvariant c₀)
  let P := catCylinderSelection D E PreservesFiniteLimitDiagrams leftExact_homotopyInvariant
  let V' := fullVertexImage (ambientLexFiberInclusion p y hy)
  let B' := fullVertexImage (ambientLexFiberInclusion q y hy)
  let r := restrictFiber q (simplicialRightConeDiagram.app J) hq y
  have hnat : r ≫ ambientLexFiberInclusion p y hy = ambientLexFiberInclusion q y hy ≫ r₁ :=
    ambientLexFiberInclusion_naturality q _ hq y hy
  have hR : B' ≤ V'.preimage r₁ := by
    change fullVertexImage (ambientLexFiberInclusion q y hy) ≤
      (fullVertexImage (ambientLexFiberInclusion p y hy)).preimage r₁
    rw [← range_ambientLexFiberInclusion, ← range_ambientLexFiberInclusion]
    rintro n _ ⟨z, rfl⟩
    exact ⟨r.app n z, congrArg (fun k ↦ k.app n z) hnat⟩
  have h₀ : f₀ ≫ a₀ = f ≫ e₀ := by
    have h := intervalApexRestriction_comm t 0 ht₀ htApex (conePoint_eq_const c₀)
      (edgeEndpoint_zero_catInfinityEdge F) w
    have hh := congrArg (fun k ↦ k ≫ thinPointFiberCylinder (catInfinity.vertexEquiv.symm C)
      (catInfinity.vertexEquiv.symm E)) h
    dsimp only [f₀, a₀, f, e₀, coneApexCylinderMap, thinCompletionSource]
    exact (Category.assoc _ _ _).symm.trans (hh.trans (Category.assoc _ _ _))
  have h₁ : f₁ ≫ a₁ = f ≫ e₁ := by
    have h := intervalApexRestriction_comm t 1 ht₁ htApex (conePoint_eq_const d)
      (edgeEndpoint_one_catInfinityEdge F) w
    have hh := congrArg (fun k ↦ k ≫ thinPointFiberCylinder (catInfinity.vertexEquiv.symm D)
      (catInfinity.vertexEquiv.symm E)) h
    dsimp only [f₁, a₁, f, e₁, coneApexCylinderMap, thinCompletionTarget]
    exact (Category.assoc _ _ _).symm.trans (hh.trans (Category.assoc _ _ _))
  let : E.val.Quasicategory := E.property
  have hE : AdmitsFiniteColimits E.val.op := by
    have h := ((factorsThrough_catInfinityLex_iff (y ≫ catInfinityLex.{u}.ι)).1 ⟨y, rfl⟩).1 (𝟙 _)
    rw [Category.id_comp, hy, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h
    exact h
  obtain ⟨he, hWe⟩ := exists_thinCompletionSelectedRestriction F PreservesFiniteLimitDiagrams
    (stagewiseExact c₀ E) leftExact_homotopyInvariant (stagewiseExact_homotopyInvariant c₀)
    (fun G hG j ↦ (Category.assoc (coconeLegFunctor c₀ j) F G) ▸ (hLegs j).comp hG)
    (hCompletion E.val hE)
  let : (simplicialUndercategoryFiber c₀ w).KanComplex := kanComplex_simplicialUndercategoryFiber c₀ w
  let : (cylinderFrom C E).KanComplex := cylinderMappingFiber_kanComplex _ _
  have hA : WE (fiberPreimageMap a₀ Q) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_fiberPreimageMap a₀ _ ((homotopyInverse_iff_geometricWeakEquivalence _).2
        (geometricWeakEquivalence_coneApexCylinderMap c₀ E)))
  have hG : WE (subcomplexRestriction r₁ B' V' hR) :=
    geometricWeakEquivalence_selectedCoconeRestriction f₀ f₁ f r₀ r₁ a₀ a₁ e₀ e₁ Q P V' B'
      h₀ h₁ (intervalBaseRestriction_comm t ht₀ ht₁ c.diagram hd w)
      (preimage_ambientLexFiber_stagewise p c₀ c.diagram y E hy)
      (preimage_ambientLexFiber_apex q y E hy) hR he hA hWe
      (trivialKanFibrations_restrictFiber t _ (apexInterval_rightAnodyne J) htApex w)
      (trivialKanFibrations_restrictFiber t _ (completedEnd_rightAnodyne J) ht₁ w)
      (trivialKanFibrations_ambientColimitRestriction c₀ c.isColimit _ c.diagram w)
  have hEq : (ambientLexFiberIso q y hy).hom ≫ subcomplexRestriction r₁ B' V' hR =
      r ≫ (ambientLexFiberIso p y hy).hom := by
    apply (cancel_mono V'.ι).1
    rw [Category.assoc, subcomplexRestriction_ι, ← Category.assoc, ambientLexFiberIso_hom_ι,
      Category.assoc, ambientLexFiberIso_hom_ι, hnat]
  have hRWe : WE r := (WE.cancel_right_of_respectsIso _ _).1
    (hEq ▸ WE.comp_mem _ _ (MorphismProperty.of_isIso _ _) hG)
  let : (simplicialUndercategoryFiber q y).KanComplex := kanComplex_simplicialUndercategoryFiber q y
  let : (simplicialUndercategoryFiber p y).KanComplex := kanComplex_simplicialUndercategoryFiber p y
  have hRInv := (homotopyInverse_iff_geometricWeakEquivalence r).2 hRWe
  subst p
  exact hRInv


set_option maxHeartbeats 1000000 in
/-- The completed cocone of HTT Lemma 6.3.4.4, assuming the ambient
Cat∞ colimit and the dual completion with the chosen relations. -/
theorem exists_colimitDiagram_catInfinityLex_of_completion
    (hCompletion : HasFiniteLimitCompletionsWithRelations.{u})
    {J : SSet.{u+1}} [Small.{u} (J _⦋0⦌)] {p : J ⟶ catLex} (c : AmbientColimit p) :
    ∃ q : simplicialRightCone J ⟶ catLex,
      simplicialRightConeDiagram.app J ≫ q = p ∧ IsColimitDiagram q := by
  obtain ⟨D, F, _, hLegs, q, hq, hApex, ⟨t, ht₀, ht₁, htApex⟩, hUP⟩ :=
    exists_completedCocone hCompletion c
  have hD : coconeApex (q ≫ catInfinityLex.{u}.ι) = D := by
    change catInfinity.vertexEquiv (SSet.yonedaEquiv
      (simplicialRightConePoint.app J ≫ q ≫ catInfinityLex.{u}.ι)) = D
    exact (congrArg (fun v : (Δ[0] : SSet.{u+1}) ⟶ catInfinity.{u} ↦
      catInfinity.vertexEquiv (SSet.yonedaEquiv v)) ((Category.assoc _ _ _).trans hApex)).trans
      (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  have hl (D' : SmallQuasicategory.{u}) (hD' : coconeApex (q ≫ catInfinityLex.{u}.ι) = D')
      (F' : (coconeApex c.cocone).val ⟶ D'.val)
      (htApex' : simplicialJoinInr J Δ[1] ≫ t = completionEdge F')
      (hLegs' : ∀ j, PreservesFiniteLimitDiagrams (coconeLegFunctor c.cocone j ≫ F'))
      (hUP' : ∀ (E : SSet.{u}) [E.Quasicategory] (_ : AdmitsFiniteColimits E.op),
        categoricalEquivalences (restrictFunctors (E := E) F' (P := PreservesFiniteLimitDiagrams)
          (Q := fun G ↦ ∀ j, PreservesFiniteLimitDiagrams (coconeLegFunctor c.cocone j ≫ G))
          (fun G hG j ↦ (Category.assoc (coconeLegFunctor c.cocone j) F' G) ▸ (hLegs' j).comp hG))) :
      IsColimitDiagram q := by
    subst D'
    exact isColimitDiagram_completedCocone c q hq F' t ht₀ ht₁ htApex' hLegs' hUP'
  exact ⟨q, hq, hl D hD F htApex hLegs hUP⟩

end

end HigherToposTheory.FiniteLimitColimit
