module

import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import HigherToposTheory.Chapter1.SimplicialSetSelfTensor
import HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter5.ReflectiveBousfieldLocalizations

/-!
# Spaces which are empty or contractible

Localize the ∞-category of spaces at the single map from two points to one point. A Kan complex `Z`
is local if and only if its diagonal is a weak equivalence, that is, `Z` is empty or contractible.
The reflection sends a nonempty space to the point and fixes the empty space. HTT A.3.7.8 gives a
localization of the Kan–Quillen model structure. Its fibrant objects are the Kan complexes which are
empty or contractible. A map `X ⟶ Y` is a weak equivalence if and only if `X` is nonempty whenever
`Y` is. So any map between nonempty simplicial sets becomes a weak equivalence, while the inclusion
of the empty simplicial set in the point does not.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HigherToposTheory HomotopicalAlgebra
open HigherToposTheory.BifibrantNerve Limits MonoidalCategory MonoidalClosed MorphismProperty
open Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

namespace ReflectiveBousfieldLocalizationsExamples

attribute [local instance] kanQuillenModelCategory

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

private abbrev twoPoints : SSet.{0} := (Functor.const _).obj Bool

private abbrev point : SSet.{0} := 𝟙_ SSet.{0}

private abbrev collapse : twoPoints ⟶ point := CartesianMonoidalCategory.toUnit _

/-- The inclusion of one of the two points. -/
private def pick (b : Bool) : point ⟶ twoPoints where
  app _ := ↾fun _ ↦ b
  naturality _ _ _ := rfl

private theorem whiskerRight_eq_pre {X Y : SSet.{0}} (f : X ⟶ Y) (Z : SSet.{0}) :
    eHomWhiskerRight SSet.{0} f Z = (pre f).app Z := by
  apply ((ihom.adjunction X).homEquiv _ _).symm.injective
  change MonoidalClosed.uncurry ((λ_ _).inv ≫ (MonoidalClosed.curry ((ρ_ _).hom ≫ f) ▷ _) ≫
    MonoidalClosed.comp X Y Z) = MonoidalClosed.uncurry ((pre f).app Z)
  rw [← Category.id_comp ((pre f).app Z), MonoidalClosed.uncurry_pre_app,
    MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
    MonoidalClosed.compTranspose, associator_inv_naturality_middle_assoc]
  have hev : (X ◁ MonoidalClosed.curry ((ρ_ X).hom ≫ f)) ≫ (ihom.ev X).app Y =
      (ρ_ X).hom ≫ f := by
    rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  rw [← MonoidalCategory.comp_whiskerRight_assoc, hev]
  simp [MonoidalClosed.uncurry_id_eq_ev]

private theorem toUnit_eq {X : SSet.{0}} (f g : X ⟶ point) : f = g :=
  CartesianMonoidalCategory.toUnit_unique f g

private theorem point_kan : point.KanComplex :=
  (kanComplex_iff_hornFilling _).2 fun _ _ _ ↦
    ⟨CartesianMonoidalCategory.toUnit _, toUnit_eq _ _⟩

attribute [local instance] point_kan

private theorem isEmpty_of_map {X Y : SSet.{0}} (f : X ⟶ Y) (h : IsEmpty (Y _⦋0⦌)) :
    IsEmpty (X _⦋0⦌) := ⟨fun x ↦ h.false (f.app _ x)⟩

private theorem isEmpty_simplices {X : SSet.{0}} (h : IsEmpty (X _⦋0⦌)) (n : SimplexCategoryᵒᵖ) :
    IsEmpty (X.obj n) := ⟨fun x ↦ h.false (X.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)⟩

private theorem isIso_of_isEmpty {X Y : SSet.{0}} (f : X ⟶ Y) (h : IsEmpty (Y _⦋0⦌)) :
    IsIso f := by
  have (n : SimplexCategoryᵒᵖ) : IsIso (f.app n) := (isIso_iff_bijective _).2
    ⟨fun x ↦ ((isEmpty_simplices (isEmpty_of_map f h) n).false x).elim,
      fun y ↦ ((isEmpty_simplices h n).false y).elim⟩
  exact NatIso.isIso_of_isIso_app f

private theorem empty_kan {X : SSet.{0}} (h : IsEmpty (X _⦋0⦌)) : X.KanComplex := by
  refine (kanComplex_iff_hornFilling _).2 fun n i f ↦ ?_
  obtain ⟨j, hj⟩ := exists_ne i
  exact ((isEmpty_simplices h _).false (f.app _ (SSet.horn.face i j hj))).elim

/-- Empty or contractible. -/
private def IsSubsingletonSpace (Z : SSet.{0}) : Prop :=
  IsEmpty (Z _⦋0⦌) ∨ WeakEquivalence (CartesianMonoidalCategory.toUnit Z)

/-- If the diagonal `Z ⟶ Z × Z` is a weak equivalence, then `Z` is empty or contractible. -/
private theorem isSubsingletonSpace_of_pre (Z : SSet.{0})
    (h : WeakEquivalence ((pre collapse).app Z)) : IsSubsingletonSpace Z := by
  refine or_iff_not_imp_left.2 fun hZ ↦ ?_
  obtain ⟨z⟩ := not_isEmpty_iff.1 hZ
  let q := (weakEquivalences SSet.{0}).Q
  have : IsIso (q.map ((pre collapse).app Z)) := (weakEquivalence_iff_localization_isIso _).1 h
  have hs (b : Bool) : (pre collapse).app Z ≫ (pre (pick b)).app Z = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← pre_map, toUnit_eq (pick b ≫ collapse) (𝟙 _), pre_id]
    rfl
  have hpick : q.map ((pre (pick true)).app Z) = q.map ((pre (pick false)).app Z) := by
    rw [← cancel_epi (q.map ((pre collapse).app Z)), ← q.map_comp, ← q.map_comp, hs, hs]
  let c : point ⟶ Z := (SSet.unitHomEquiv Z).symm z
  let m : twoPoints ⊗ Z ⟶ Z :=
    { app n := ↾fun x ↦ bif x.1 then x.2 else (CartesianMonoidalCategory.toUnit Z ≫ c).app n x.2
      naturality n k φ := by
        ext ⟨b, x⟩
        cases b
        · exact ConcreteCategory.congr_hom
            ((CartesianMonoidalCategory.toUnit Z ≫ c).naturality φ) x
        · rfl }
  have hm (b : Bool) : MonoidalClosed.curry m ≫ (pre (pick b)).app Z ≫ (λ_ _).inv ≫
      (ihom.ev point).app Z = (λ_ Z).inv ≫ pick b ▷ Z ≫ m := by
    rw [← Category.assoc, MonoidalClosed.curry_pre_app, leftUnitor_inv_naturality_assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  have h₁ : (λ_ Z).inv ≫ pick true ▷ Z ≫ m = 𝟙 Z := rfl
  have h₀ : (λ_ Z).inv ≫ pick false ▷ Z ≫ m = CartesianMonoidalCategory.toUnit Z ≫ c := rfl
  have hq : q.map (CartesianMonoidalCategory.toUnit Z) ≫ q.map c = 𝟙 _ := by
    rw [← q.map_comp, ← h₀, ← q.map_id, ← h₁, ← hm, ← hm]
    simp only [q.map_comp, hpick]
  refine (weakEquivalence_iff_localization_isIso _).2 ⟨q.map c, hq, ?_⟩
  rw [← q.map_comp, toUnit_eq (c ≫ _) (𝟙 _), q.map_id]

private theorem ihom_toUnit {Z : SSet.{0}} [Z.KanComplex]
    (hZ : WeakEquivalence (CartesianMonoidalCategory.toUnit Z)) (X : SSet.{0}) :
    WeakEquivalence (CartesianMonoidalCategory.toUnit ((ihom X).obj Z)) := by
  have h : WeakEquivalence ((ihom X).map (CartesianMonoidalCategory.toUnit Z)) :=
    ⟨simplicialGeometricWeakEquivalences_ihom_map X hZ.mem⟩
  have ht : IsTerminal ((ihom X).obj point) :=
    IsTerminal.isTerminalObj _ _ CartesianMonoidalCategory.isTerminalTensorUnit
  have : IsIso (CartesianMonoidalCategory.toUnit ((ihom X).obj point)) :=
    isIso_of_isTerminal ht CartesianMonoidalCategory.isTerminalTensorUnit _
  rw [toUnit_eq (CartesianMonoidalCategory.toUnit ((ihom X).obj Z))
    ((ihom X).map (CartesianMonoidalCategory.toUnit Z) ≫ CartesianMonoidalCategory.toUnit _)]
  infer_instance

/-- An empty or contractible Kan complex does not distinguish two spaces which are both empty or
both nonempty. -/
private theorem pre_weakEquivalence {Z : SSet.{0}} [Z.KanComplex] (hZ : IsSubsingletonSpace Z)
    {X Y : SSet.{0}} (f : X ⟶ Y) (hf : Nonempty (Y _⦋0⦌) → Nonempty (X _⦋0⦌)) :
    WeakEquivalence ((pre f).app Z) := by
  rcases hZ with hZ | hZ
  · by_cases hY : Nonempty (Y _⦋0⦌)
    · obtain ⟨x⟩ := hf hY
      have : IsIso ((pre f).app Z) := isIso_of_isEmpty _ ⟨fun g ↦ hZ.false
        ((MonoidalClosed.uncurry ((SSet.unitHomEquiv _).symm g)).app _ (x, PUnit.unit))⟩
      infer_instance
    · have : IsIso f := isIso_of_isEmpty f (not_nonempty_iff.1 hY)
      have : IsIso ((pre f).app Z) :=
        inferInstanceAs (IsIso ((MonoidalClosed.internalHom.map f.op).app Z))
      infer_instance
  · have h₁ := ihom_toUnit hZ X
    have h₂ : WeakEquivalence ((pre f).app Z ≫
        CartesianMonoidalCategory.toUnit ((ihom X).obj Z)) := by
      rw [toUnit_eq (_ ≫ _) (CartesianMonoidalCategory.toUnit _)]
      exact ihom_toUnit hZ Y
    exact weakEquivalence_of_postcomp _ (CartesianMonoidalCategory.toUnit ((ihom X).obj Z))

private theorem simplicial : IsSimplicialModelCategory.{0} SSet.{0} :=
  ⟨simplicialSetTensorCotensor.{0}, simplicialSetTensorCotensor_isModelCompatible⟩

private theorem combinatorial : IsCombinatorialModelCategory.{0} SSet.{0} := by
  obtain ⟨_, _, _, hI, hJ⟩ := KanModelStructure.combinatorial.{0}
  exact .of_generators hI hJ

private theorem isCofibrant (X : SSet.{0}) : IsCofibrant X :=
  (isCofibrant_iff X).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)

/-- A Kan complex as a bifibrant object. -/
private def bifibrant (X : SSet.{0}) [hX : X.KanComplex] : BifibrantObject SSet.{0} :=
  ⟨X, isCofibrant X, (isFibrant_iff X).2 hX⟩

private abbrev collapseEdge := nerveEdgeOfHom (C := BifibrantObject SSet.{0})
  (X := bifibrant twoPoints) (Y := bifibrant point) (ObjectProperty.homMk collapse)

/-- The single edge at which the ∞-category of spaces is localized. -/
private abbrev arrows : Unit → ((Δ[1] : SSet.{1}) ⟶ bifibrantNerve SSet.{0}) :=
  fun _ ↦ SSet.yonedaEquiv.symm collapseEdge.edge

private abbrev spaceAt (z : (bifibrantNerve SSet.{0}) _⦋0⦌) : SSet.{0} := object z

private instance (z : (bifibrantNerve SSet.{0}) _⦋0⦌) : (spaceAt z).KanComplex :=
  (isFibrant_iff _).1 (inferInstanceAs (IsFibrant (object z)))

private theorem isIso_precompose_iff {x y : (bifibrantNerve SSet.{0}) _⦋0⦌} (e : Edge x y)
    (z : (bifibrantNerve SSet.{0}) _⦋0⦌) :
    IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
        (SimplicialMap.homotopyEnrichmentVertex (bifibrantNerve SSet.{0}) z)) ↔
      WeakEquivalence ((pre (morphism e)).app (spaceAt z)) := by
  rw [← whiskerRight_eq_pre]
  refine (isIso_homotopyHomPrecompose_iff_eHomWhiskerRight
    (fun X Y : BifibrantObject SSet.{0} ↦
      IsSimplicialModelCategory.kanComplex_eHom simplicial X.obj Y.obj) e z).trans ?_
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.mem⟩

private theorem isLocal_iff_edge {x y : (bifibrantNerve SSet.{0}) _⦋0⦌} (e : Edge x y)
    (z : (bifibrantNerve SSet.{0}) _⦋0⦌) :
    LocalizationLeftAdjoints.IsLocal (fun _ : Unit ↦ SSet.yonedaEquiv.symm e.edge) z ↔
      IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge e)
        (SimplicialMap.homotopyEnrichmentVertex (bifibrantNerve SSet.{0}) z)) := by
  obtain ⟨(t : (bifibrantNerve SSet.{0}) _⦋1⦌), h₀, h₁⟩ := e
  subst h₀ h₁
  have key (s t : (bifibrantNerve SSet.{0}) _⦋1⦌) (hs : s = t) :
      IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge (Edge.mk' s))
        (SimplicialMap.homotopyEnrichmentVertex (bifibrantNerve SSet.{0}) z)) ↔
        IsIso (homotopyHomPrecompose (homotopyEnrichmentEdge (Edge.mk' t))
          (SimplicialMap.homotopyEnrichmentVertex (bifibrantNerve SSet.{0}) z)) := by
    subst hs
    exact Iff.rfl
  have h : SSet.yonedaEquiv (SSet.yonedaEquiv.symm t) = t := Equiv.apply_symm_apply _ _
  have ht := key _ t h
  exact ⟨fun h ↦ ht.1 (h ()), fun h _ ↦ ht.2 h⟩

private def P : ObjectProperty (bifibrantNerve SSet.{0}).HomotopyCategory :=
  fun a ↦ IsSubsingletonSpace (spaceAt (HomotopyCategory.objEquiv a))

private theorem P_iff_isLocal (z : (bifibrantNerve SSet.{0}) _⦋0⦌) :
    P (HomotopyCategory.mk z) ↔ LocalizationLeftAdjoints.IsLocal arrows z := by
  rw [isLocal_iff_edge, isIso_precompose_iff]
  have : morphism collapseEdge = collapse := toUnit_eq _ _
  rw [this]
  exact ⟨fun h ↦ pre_weakEquivalence h _ fun _ ↦ ⟨true⟩, isSubsingletonSpace_of_pre _⟩

private theorem edge_source {X : SSet.{1}} {x y : X _⦋0⦌} (e : Edge x y) :
    (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x :=
  Eq.trans (congrArg (fun φ ↦ X.map φ e.edge) (Quiver.Hom.unop_inj (by ext i; fin_cases i; rfl)))
    e.src_eq

private theorem exists_localization {X Y : BifibrantObject SSet.{0}} (g : X ⟶ Y)
    (hY : IsSubsingletonSpace Y.obj) (hg : Nonempty (Y.obj _⦋0⦌) → Nonempty (X.obj _⦋0⦌)) :
    ∃ f : (Δ[1] : SSet.{1}) ⟶ bifibrantNerve SSet.{0},
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = (simplicialNerveVertexEquiv _).symm X ∧
        IsLocalizationMorphism P f := by
  have : (bifibrantNerve SSet.{0}).Quasicategory := quasicategory simplicial
  refine ⟨SSet.yonedaEquiv.symm (nerveEdgeOfHom g).edge, ?_,
    (isLocalizationMorphism_iff_isIso_precompose_edge P (nerveEdgeOfHom g)).2 ⟨hY, fun z hz ↦ ?_⟩⟩
  · exact edge_source (nerveEdgeOfHom g)
  · exact (isIso_precompose_iff _ z).2 (pre_weakEquivalence hz _ hg)

private theorem P_isReflective : IsReflectiveSubcategory P := by
  have : (bifibrantNerve SSet.{0}).Quasicategory := quasicategory simplicial
  refine isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism P fun x ↦ ?_
  obtain ⟨X, rfl⟩ := (simplicialNerveVertexEquiv _).symm.surjective x
  by_cases hX : Nonempty (X.obj _⦋0⦌)
  · have : WeakEquivalence (CartesianMonoidalCategory.toUnit point) := by
      rw [toUnit_eq (CartesianMonoidalCategory.toUnit point) (𝟙 _)]
      infer_instance
    exact exists_localization (Y := bifibrant point)
      (ObjectProperty.homMk (CartesianMonoidalCategory.toUnit X.obj)) (.inr this) fun _ ↦ hX
  · exact exists_localization (𝟙 X) (.inl (not_nonempty_iff.1 hX)) id

private theorem isSubsingletonSpace_of_iso {X Y : SSet.{0}} [X.KanComplex] [Y.KanComplex]
    (e : (weakEquivalences SSet.{0}).Q.obj X ≅ (weakEquivalences SSet.{0}).Q.obj Y)
    (hX : IsSubsingletonSpace X) : IsSubsingletonSpace Y := by
  have := isCofibrant X
  have := isCofibrant Y
  have : IsFibrant X := (isFibrant_iff X).2 inferInstance
  have : IsFibrant Y := (isFibrant_iff Y).2 inferInstance
  obtain ⟨p, hp⟩ := map_surjective_of_isLocalization (weakEquivalences SSet.{0}).Q X Y e.hom
  obtain ⟨r, -⟩ := map_surjective_of_isLocalization (weakEquivalences SSet.{0}).Q Y X e.inv
  refine hX.imp (isEmpty_of_map r) fun h ↦ ?_
  have : WeakEquivalence p :=
    (weakEquivalence_iff_localization_isIso p).2 (hp.symm ▸ inferInstance)
  have : WeakEquivalence (p ≫ CartesianMonoidalCategory.toUnit Y) := by
    rwa [toUnit_eq (p ≫ _) (CartesianMonoidalCategory.toUnit X)]
  exact weakEquivalence_of_precomp p _

private theorem P_inv_iff (X : SSet.{0}) [X.KanComplex] :
    P ((toLocalization simplicial).inv.obj ((weakEquivalences SSet.{0}).Q.obj X)) ↔
      IsSubsingletonSpace X := by
  let Φ := toLocalization simplicial
  let a := Φ.inv.obj ((weakEquivalences SSet.{0}).Q.obj X)
  let e : (weakEquivalences SSet.{0}).Q.obj (spaceAt (HomotopyCategory.objEquiv a)) ≅
      (weakEquivalences SSet.{0}).Q.obj X := Φ.asEquivalence.counitIso.app _
  exact ⟨isSubsingletonSpace_of_iso e, isSubsingletonSpace_of_iso e.symm⟩

private theorem exists_retraction {C : Type*} [Category* C] [ModelCategory C] {A B : C}
    (i : A ⟶ B) (hc : cofibrations C i) (hw : weakEquivalences C i) (hA : IsFibrant A) :
    Nonempty (B ⟶ A) := by
  let : Cofibration i := ⟨hc⟩
  let : WeakEquivalence i := ⟨hw⟩
  let sq : CommSq (𝟙 A) i (terminal.from A) (terminal.from B) := ⟨terminalIsTerminal.hom_ext _ _⟩
  exact ⟨sq.lift⟩

/-- The localization of HTT A.3.7.8, with both clauses read off. -/
example : ∃ A' : LeftBousfieldLocalization SSet.{0},
    (letI := A'.model; IsCombinatorialModelCategory.{0} SSet.{0}) ∧
    (letI := A'.model; IsSimplicialModelCategory.{0} SSet.{0}) ∧
    (∀ X : SSet.{0}, modelIsFibrant A'.model X ↔ X.KanComplex ∧ IsSubsingletonSpace X) ∧
    ∀ ⦃X Y : SSet.{0}⦄ (f : X ⟶ Y), modelWeakEquivalences A'.model f ↔
      (Nonempty (Y _⦋0⦌) → Nonempty (X _⦋0⦌)) := by
  obtain ⟨L, hL⟩ := P_isReflective
  obtain ⟨A', h₁, h₂, -, hfib, hweak⟩ := exists_bousfieldLocalization_of_reflective
    combinatorial KanModelStructure.leftProper simplicial P hL arrows P_iff_isLocal
  have hfib' (X : SSet.{0}) :
      modelIsFibrant A'.model X ↔ X.KanComplex ∧ IsSubsingletonSpace X := by
    refine (hfib X).trans ((and_congr_left' (isFibrant_iff X)).trans
      (and_congr_right fun hX ↦ ?_))
    have : X.KanComplex := hX
    exact P_inv_iff X
  refine ⟨A', h₁, h₂, hfib', fun X Y f ↦ ⟨fun hf hY ↦ ?_, fun hf ↦ (hweak f).2 ?_⟩⟩
  · by_contra hX
    have hX := not_nonempty_iff.1 hX
    have hm : Mono f := by
      have (n : SimplexCategoryᵒᵖ) : Mono (f.app n) := (mono_iff_injective _).2
        fun x ↦ ((isEmpty_simplices hX n).false x).elim
      exact NatTrans.mono_of_mono_app f
    have hc : modelCofibrations A'.model f :=
      A'.cofibrations_eq.ge _ ((SSet.modelCategoryQuillen.cofibration_iff _).2 hm).mem
    obtain ⟨r⟩ := @exists_retraction _ _ A'.model _ _ f hc hf
      ((hfib' X).2 ⟨empty_kan hX, .inl hX⟩)
    exact (isEmpty_of_map r hX).elim hY.some
  · refine (isIso_map_reflection_inv_iff simplicial simplicialSetTensorCotensor.{0}
      simplicialSetTensorCotensor_isModelCompatible P hL _).2 fun z hz ↦ ?_
    have := isCofibrant X
    have := isCofibrant Y
    refine (isIso_derivedMappingInto_map_iff simplicialSetTensorCotensor.{0}
      simplicialSetTensorCotensor_isModelCompatible (object z) f).2 ?_
    exact whiskerRight_eq_pre f (spaceAt z) ▸ (pre_weakEquivalence hz f hf).mem

end ReflectiveBousfieldLocalizationsExamples

end
