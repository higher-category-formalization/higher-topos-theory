module

public import HigherToposTheory.Chapter5.CovariantDiagramLabels
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter4.MixedNerveInvariance

/-!
# Strictification of diagrams of spaces over a simplicial category

Let `B` be a small simplicial category. Two simplicial functors from `B` to simplicial sets are
related by `HoEquiv` when they are isomorphic after inverting pointwise weak equivalences. For a map
`g : K ⟶ N(B)` whose adjunct is an equivalence and surjective on objects, every diagram of spaces
on `K` is classified by a projectively cofibrant functor with Kan values (`exists_classify`), and
functors that classify homotopic diagrams are related (`HoEquiv.of_classify`).

`family f` is the small simplicial category on an index type `I` whose mapping spaces are those of
the values of `f : I → D`.
-/

@[expose] public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory Opposite
open HomotopicalAlgebra HigherToposTheory.SimplicialPresheafDiagram
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open HigherToposTheory.NativeCoherentOpposite (O opHom)

universe v u

namespace HigherToposTheory.StrictDiagram

noncomputable section

attribute [local instance 3000] kanEnrichment kanEnriched

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

variable {A B S : SmallSimplicialCategory.{u}}

/-- Two covariant diagrams are isomorphic after inverting pointwise weak equivalences. -/
def HoEquiv (F G : CovDiagram B) : Prop :=
  Nonempty ((projectiveWeakEquivalences (O B)).Q.obj F ≅ (projectiveWeakEquivalences (O B)).Q.obj G)

namespace HoEquiv

theorem refl (F : CovDiagram B) : HoEquiv F F := ⟨Iso.refl _⟩

theorem symm {F G : CovDiagram B} (h : HoEquiv F G) : HoEquiv G F := h.elim fun e ↦ ⟨e.symm⟩

theorem trans {F G H : CovDiagram B} (h : HoEquiv F G) (k : HoEquiv G H) : HoEquiv F H :=
  h.elim fun e ↦ k.elim fun e' ↦ ⟨e ≪≫ e'⟩

theorem of_map {F G : CovDiagram B} (α : F ⟶ G) (hα : projectiveWeakEquivalences (O B) α) :
    HoEquiv F G :=
  have := Localization.inverts (projectiveWeakEquivalences (O B)).Q
    (projectiveWeakEquivalences (O B)) α hα
  ⟨asIso ((projectiveWeakEquivalences (O B)).Q.map α)⟩

private theorem iff_of_eq {W : MorphismProperty (CovDiagram B)}
    (h : W = projectiveWeakEquivalences (O B)) (F G : CovDiagram B) :
    HoEquiv F G ↔ Nonempty (W.Q.obj F ≅ W.Q.obj G) := by
  subst h
  rfl

end HoEquiv

/-- The two descriptions of the restriction of a covariant diagram agree. -/
private def restrictToPull (φ : A ⟶ B) (F : CovDiagram B) :
    (restrict (opHom φ)).obj F ⟶ F.pull φ :=
  SimplicialPresheaf.Transformation.ofAction (fun _ ↦ 𝟙 _) (fun x y ↦ by
    have h := restrictValueIso_action (opHom φ) F x y
    simp only [restrictValueIso, Iso.refl_hom] at h
    refine h.trans ?_
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, v⟩
    rfl)

private theorem restrictToPull_weakEquivalence (φ : A ⟶ B) (F : CovDiagram B) :
    projectiveWeakEquivalences (O A) (restrictToPull φ F) := by
  intro x
  have h : component (restrictToPull φ F) x = 𝟙 _ :=
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _
  rw [h]
  exact simplicialGeometricWeakEquivalences.id_mem _

theorem HoEquiv.pull {F G : CovDiagram B} (h : HoEquiv F G) (φ : A ⟶ B) :
    HoEquiv (F.pull φ) (G.pull φ) := by
  have hR : (projectiveWeakEquivalences (O B)).IsInvertedBy
      (restrict (opHom φ) ⋙ (projectiveWeakEquivalences (O A)).Q) := by
    intro X Y a ha
    refine Localization.inverts (projectiveWeakEquivalences (O A)).Q
      (projectiveWeakEquivalences (O A)) _ fun x ↦ ?_
    rw [restrict_component]
    exact ha _
  obtain ⟨e⟩ := h
  have hfac := Localization.Construction.fac _ hR
  have e' := (eqToIso (congrArg (fun T ↦ T.obj F) hfac)).symm ≪≫
    (Localization.Construction.lift _ hR).mapIso e ≪≫ eqToIso (congrArg (fun T ↦ T.obj G) hfac)
  exact ((HoEquiv.of_map _ (restrictToPull_weakEquivalence φ F)).symm.trans ⟨e'⟩).trans
    (HoEquiv.of_map _ (restrictToPull_weakEquivalence φ G))

/-- The lifting property of a projectively cofibrant covariant diagram. -/
def CovDiagram.IsCof (F : CovDiagram B) : Prop :=
  ∀ ⦃X Y : CovDiagram B⦄ (p : X ⟶ Y), projectiveTrivialFibrations (O B) p →
    ∀ g : F ⟶ Y, ∃ l : F ⟶ X, l ≫ p = g

section Model

variable [ModelCategory (CovDiagram B)]
  (hC : cofibrations (CovDiagram B) = SimplicialPresheafDiagram.projectiveCofibrations (O B))
  (hW : weakEquivalences (CovDiagram B) = projectiveWeakEquivalences (O B))
  (hF : fibrations (CovDiagram B) = SimplicialPresheafDiagram.projectiveFibrations (O B))

include hF in
private theorem isFibrant_iff_isKan (F : CovDiagram B) : IsFibrant F ↔ F.IsKan :=
  (isFibrant_iff_kanComplex _ hF F).trans ⟨fun h x ↦ h (op x), fun h x ↦ h x.unop⟩

include hC in
private theorem isCof_of_isCofibrant (F : CovDiagram B) [IsCofibrant F] : F.IsCof := by
  intro X Y p hp g
  have h : Cofibration (initial.to F) := inferInstance
  rw [cofibration_iff, hC] at h
  have sq : CommSq (initial.to X) (initial.to F) p g := ⟨initialIsInitial.hom_ext _ _⟩
  have := h p hp
  exact ⟨sq.lift, sq.fac_right⟩

end Model

/-- Diagrams with Kan values that become isomorphic in the homotopy category are joined by a
span of weak equivalences from a cofibrant diagram with Kan values. -/
theorem HoEquiv.exists_span {F G : CovDiagram B} (h : HoEquiv F G) (hF : F.IsKan) (hG : G.IsKan) :
    ∃ (X : CovDiagram B) (a : X ⟶ F) (b : X ⟶ G), X.IsCof ∧ X.IsKan ∧
      projectiveWeakEquivalences (O B) a ∧ projectiveWeakEquivalences (O B) b := by
  obtain ⟨M, hC, hW, hFib⟩ := exists_projectiveModelCategory (O B)
  let := M
  have : IsFibrant F := (isFibrant_iff_isKan hFib F).2 hF
  have : IsFibrant G := (isFibrant_iff_isKan hFib G).2 hG
  obtain ⟨e⟩ := (HoEquiv.iff_of_eq hW F G).1 h
  let Q := (weakEquivalences (CovDiagram B)).Q
  let X := CofibrantObject.HoCat.resolutionObj F
  let p : X ⟶ F := CofibrantObject.HoCat.pResolutionObj F
  obtain ⟨b, hb⟩ := map_surjective_of_isLocalization (X := X) (Y := G) Q (Q.map p ≫ e.hom)
  have hp : IsIso (Q.map p) := (weakEquivalence_iff_localization_isIso p).1 inferInstance
  have hb' : WeakEquivalence b := by
    rw [weakEquivalence_iff_localization_isIso]
    change IsIso (Q.map b)
    rw [hb]
    infer_instance
  refine ⟨X, p, b, isCof_of_isCofibrant hC X, (isFibrant_iff_isKan hFib X).1 inferInstance, ?_, ?_⟩
  · rw [← hW]
    exact (weakEquivalence_iff p).1 inferInstance
  · rw [← hW]
    exact (weakEquivalence_iff b).1 hb'

/-- Equivalence in the homotopy category gives equivalent classified diagrams. -/
theorem HoEquiv.classify {F G : CovDiagram B} (h : HoEquiv F G) (hF : F.IsKan) (hG : G.IsKan)
    {K : SSet.{u}} (g : K ⟶ simplicialNerveFunctor.obj B) :
    AreHomotopic (F.classify g hF) (G.classify g hG) := by
  obtain ⟨X, a, b, -, hX, ha, hb⟩ := h.exists_span hF hG
  exact (CovDiagram.classify_homotopic g hX hF a ha).symm.trans
    (CovDiagram.classify_homotopic g hX hG b hb)

private theorem opHom_isGeometricEquivalence {φ : A ⟶ B}
    (h : SimplicialFunctor.IsGeometricEquivalence φ) (hs : Function.Surjective φ.obj) :
    SimplicialFunctor.IsGeometricEquivalence (opHom φ) := by
  have h' := (SimplicialFunctor.isGeometricEquivalence_iff φ).1 h
  refine (SimplicialFunctor.isGeometricEquivalence_iff _).2 ⟨?_, ?_⟩
  · refine (SimplicialFunctor.isFullyFaithful_iff_weakEquivalence (opHom φ)).2 fun x y ↦ ?_
    exact (SimplicialFunctor.isFullyFaithful_iff_weakEquivalence φ).1 h'.1 y.unop x.unop
  · refine Functor.essSurj_of_surj fun d ↦ ?_
    obtain ⟨x, hx⟩ := hs (show O B from d).unop
    exact ⟨op x, congrArg op hx⟩

section Equivalence

variable {φ : A ⟶ B} (hφ : SimplicialFunctor.IsGeometricEquivalence φ)
  (hs : Function.Surjective φ.obj)

include hφ hs

/-- Restriction along an equivalence reflects equivalence in the homotopy category. -/
theorem HoEquiv.of_pull {F G : CovDiagram B} (hF : F.IsKan) (hG : G.IsKan)
    (h : HoEquiv (F.pull φ) (G.pull φ)) : HoEquiv F G := by
  obtain ⟨M, hC, hW, hFib⟩ := exists_projectiveModelCategory (O B)
  obtain ⟨M', hC', hW', hFib'⟩ := exists_projectiveModelCategory (O A)
  let := M
  let := M'
  let q := isQuillenAdjunction_extendAdjunction (opHom φ) hW' hFib' hW hFib
  have hq : q.rightDerived.IsEquivalence := (isQuillenEquivalence_extendAdjunction (opHom φ)
    (opHom_isGeometricEquivalence hφ hs) hC' hW' hFib' hC hW hFib).2
  have : IsFibrant F := (isFibrant_iff_isKan hFib F).2 hF
  have : IsFibrant G := (isFibrant_iff_isKan hFib G).2 hG
  have h' : HoEquiv ((restrict (opHom φ)).obj F) ((restrict (opHom φ)).obj G) :=
    ((HoEquiv.of_map _ (restrictToPull_weakEquivalence φ F)).trans h).trans
      (HoEquiv.of_map _ (restrictToPull_weakEquivalence φ G)).symm
  obtain ⟨e⟩ := (HoEquiv.iff_of_eq hW' _ _).1 h'
  refine (HoEquiv.iff_of_eq hW F G).2 ⟨q.rightDerived.preimageIso
    ((asIso (q.rightComparison.app F)).symm ≪≫ e ≪≫ asIso (q.rightComparison.app G))⟩

/-- Along an equivalence every diagram with Kan values is, in the homotopy category, the
restriction of a cofibrant diagram with Kan values. -/
theorem exists_pull (Φ : CovDiagram A) :
    ∃ Ψ : CovDiagram B, Ψ.IsCof ∧ Ψ.IsKan ∧ HoEquiv (Ψ.pull φ) Φ := by
  obtain ⟨M, hC, hW, hFib⟩ := exists_projectiveModelCategory (O B)
  obtain ⟨M', hC', hW', hFib'⟩ := exists_projectiveModelCategory (O A)
  let := M
  let := M'
  let q := isQuillenAdjunction_extendAdjunction (opHom φ) hW' hFib' hW hFib
  have hq : q.rightDerived.IsEquivalence := (isQuillenEquivalence_extendAdjunction (opHom φ)
    (opHom_isGeometricEquivalence hφ hs) hC' hW' hFib' hC hW hFib).2
  let Q := (weakEquivalences (CovDiagram B)).Q
  obtain ⟨Ψ₀, hΨ₀⟩ : ∃ Ψ₀, Q.obj Ψ₀ =
      q.rightDerived.objPreimage ((weakEquivalences (CovDiagram A)).Q.obj Φ) :=
    (Localization.Construction.objEquiv _).surjective _
  let Ψ₁ := FibrantObject.HoCat.resolutionObj Ψ₀
  let j : Ψ₀ ⟶ Ψ₁ := FibrantObject.HoCat.iResolutionObj Ψ₀
  let Ψ := CofibrantObject.HoCat.resolutionObj Ψ₁
  let p : Ψ ⟶ Ψ₁ := CofibrantObject.HoCat.pResolutionObj Ψ₁
  have hj : IsIso (Q.map j) := (weakEquivalence_iff_localization_isIso j).1 inferInstance
  have hp : IsIso (Q.map p) := (weakEquivalence_iff_localization_isIso p).1 inferInstance
  let e : Q.obj Ψ ≅ q.rightDerived.objPreimage ((weakEquivalences (CovDiagram A)).Q.obj Φ) :=
    asIso (Q.map p) ≪≫ (asIso (Q.map j)).symm ≪≫ eqToIso hΨ₀
  refine ⟨Ψ, isCof_of_isCofibrant hC Ψ, (isFibrant_iff_isKan hFib Ψ).1 inferInstance,
    (HoEquiv.of_map _ (restrictToPull_weakEquivalence φ Ψ)).symm.trans
      ((HoEquiv.iff_of_eq hW' _ _).2 ⟨?_⟩)⟩
  exact asIso (q.rightComparison.app Ψ) ≪≫ q.rightDerived.mapIso e ≪≫
    q.rightDerived.objObjPreimageIso _

end Equivalence

section Family

variable {I : Type u} {D : Type v} [EnrichedCategory SSet.{u} D]

/-- The index of a family of objects, as the objects of the simplicial category it spans. -/
def FamilyIndex (_ : I → D) := I

set_option backward.isDefEq.respectTransparency false in
instance familyEnrichment (f : I → D) : EnrichedCategory SSet.{u} (FamilyIndex f) where
  Hom x y := f x ⟶[SSet.{u}] f y
  id x := eId SSet.{u} (f x)
  comp x y z := eComp SSet.{u} (f x) (f y) (f z)
  id_comp x y := e_id_comp SSet.{u} (f x) (f y)
  comp_id x y := e_comp_id SSet.{u} (f x) (f y)
  assoc w x y z := e_assoc SSet.{u} (f w) (f x) (f y) (f z)

/-- The small simplicial category with the given objects and all mapping spaces between them. -/
abbrev family (f : I → D) : SmallSimplicialCategory.{u} := EnrichedCat.of SSet.{u} (FamilyIndex f)

/-- The inclusion of the simplicial category spanned by a family. -/
def familyInclusion (f : I → D) : EnrichedFunctor SSet.{u} (family f) D where
  obj := f
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} (f x) (f y) (f z) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} (f x) (f y) (f z)
    rw [tensorHom_id, id_whiskerRight, Category.comp_id, Category.id_comp]

theorem familyInclusion_cancel (f : I → D) {T : SmallSimplicialCategory.{u}}
    {F G : T ⟶ family f} (h : ∀ x, F.obj x = G.obj x)
    (he : F.comp SSet.{u} (familyInclusion f) = G.comp SSet.{u} (familyInclusion f)) :
    F = G := by
  obtain ⟨a, m, hi, hc⟩ := F
  obtain ⟨b, n, hi', hc'⟩ := G
  change ∀ x, a x = b x at h
  obtain rfl := funext h
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  change m x y ≫ eqToHom (by rfl) = n x y
  rw [eqToHom_refl, Category.comp_id]
  have hm := eq_of_heq (EnrichedFunctor.mk.inj he).2
  have hxy := congrFun (congrFun hm x) y
  change m x y ≫ 𝟙 _ = n x y ≫ 𝟙 _ at hxy
  simpa only [Category.comp_id] using hxy

end Family

section Unit

variable {K : SSet.{u}}

private theorem unit_vertex_obj (x : coherentRealization.obj K) :
    ∃ a : K.obj (op (.mk 0)),
      EnrichedFunctor.obj (((coherentRealizationAdjunction.unit.app K).app (op (.mk 0)) a :
        cosimplicialThickening.obj (.mk 0) ⟶ coherentRealization.obj K))
        (SimplicialThickening.mk (ULift.up 0)) = x := by
  obtain ⟨a, rfl⟩ := coherentRealization_vertex_surjective K x
  refine ⟨a, ?_⟩
  rw [← coherentNerveVertexEquiv_eval, coherentNerveVertexEquiv_apply]
  refine Eq.trans (congrArg _ (LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
    coherentRealization coherentRealizationObjectsIso
    (coherentRealizationAdjunction.unit.app K) a).symm) ?_
  exact congr($(coherentRealizationAdjunction.left_triangle_components K).obj _)

/-- A functor out of the coherent realization is determined by its restriction to simplices. -/
theorem functor_ext_unit {D : Type (u + 1)} [Category.{u} D] [SimplicialCategory D]
    {G H : EnrichedFunctor SSet.{u} (coherentRealization.obj K) D}
    (h : (SSet.uliftFunctor.{u + 1, u}).map (coherentRealizationAdjunction.unit.app K) ≫
        liftedSimplicialNerveMap G =
      (SSet.uliftFunctor.{u + 1, u}).map (coherentRealizationAdjunction.unit.app K) ≫
        liftedSimplicialNerveMap H) : G = H := by
  have hs (d : SimplexCategoryᵒᵖ) (a : K.obj d) :
      EnrichedFunctor.comp SSet.{u} ((coherentRealizationAdjunction.unit.app K).app d a) G =
        EnrichedFunctor.comp SSet.{u} ((coherentRealizationAdjunction.unit.app K).app d a) H :=
    congr(($h).app d (ULift.up a))
  have ho (x : coherentRealization.obj K) : G.obj x = H.obj x := by
    obtain ⟨a, rfl⟩ := unit_vertex_obj x
    exact congr(($(hs _ a)).obj (SimplicialThickening.mk (ULift.up 0)))
  obtain ⟨f, m, hi, hc⟩ := G
  obtain ⟨f', m', hi', hc'⟩ := H
  change ∀ x, f x = f' x at ho
  obtain rfl := funext ho
  let m₁ : coherentRealization.obj K ⟶ family f := ⟨fun x ↦ x, m, hi, hc⟩
  let m₂ : coherentRealization.obj K ⟶ family f := ⟨fun x ↦ x, m', hi', hc'⟩
  have e₁ : EnrichedFunctor.comp SSet.{u} m₁ (familyInclusion f) = ⟨f, m, hi, hc⟩ :=
    EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ by
      change (m x y ≫ 𝟙 _) ≫ 𝟙 _ = m x y
      rw [Category.comp_id, Category.comp_id]
  have e₂ : EnrichedFunctor.comp SSet.{u} m₂ (familyInclusion f) = ⟨f, m', hi', hc'⟩ :=
    EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ by
      change (m' x y ≫ 𝟙 _) ≫ 𝟙 _ = m' x y
      rw [Category.comp_id, Category.comp_id]
  have hm : m₁ = m₂ := by
    apply (coherentRealizationAdjunction.homEquiv _ _).injective
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    refine familyInclusion_cancel f (T := cosimplicialThickening.obj d.unop)
      (F := (coherentRealizationAdjunction.unit.app K).app d a ≫ m₁)
      (G := (coherentRealizationAdjunction.unit.app K).app d a ≫ m₂) (fun _ ↦ rfl) ?_
    refine (HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _).trans
      (Eq.trans ?_ (HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _).symm)
    rw [e₁, e₂]
    exact hs d a
  rw [← e₁, ← e₂, hm]

private theorem classify_unit_injective {F G : CovDiagram (coherentRealization.obj K)}
    (hF : F.IsKan) (hG : G.IsKan)
    (h : F.classify (coherentRealizationAdjunction.unit.app K) hF =
      G.classify (coherentRealizationAdjunction.unit.app K) hG) : F = G :=
  congrArg (fun T ↦ CovDiagram.ofFunctor (forgetKan T))
    (functor_ext_unit (D := KanCat.{u}) h : F.label hF = G.label hG)

private theorem realization_fst_surjective {J : SSet.{u}} (x : J.obj (op (.mk 0))) :
    Function.Surjective (coherentRealization.map (fst K J)).obj := by
  intro y
  obtain ⟨a, rfl⟩ := coherentRealization_vertex_surjective K y
  exact ⟨_, LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
    coherentRealization coherentRealizationObjectsIso (fst K J) (a, x)⟩

private theorem classify_unit_reflects {F G : CovDiagram (coherentRealization.obj K)}
    (hF : F.IsKan) (hG : G.IsKan)
    (h : AreHomotopic (F.classify (coherentRealizationAdjunction.unit.app K) hF)
      (G.classify (coherentRealizationAdjunction.unit.app K) hG)) : HoEquiv F G := by
  let J := SSet.coherentIso.{u}
  let LJ := (SSet.uliftFunctor.{u + 1, u}).obj J
  have : J.KanComplex := coherentIso_kanComplex
  have : LJ.KanComplex :=
    (LeanFormalizations.Quasicategories.kanComplex_ulift_iff J).2 inferInstance
  have hJ : IsWeaklyContractible LJ :=
    (isWeaklyContractible_ulift_iff.{u, u + 1} J).2 coherentIso_isWeaklyContractible
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom hJ
    (x := ULift.up SSet.coherentIso.x₀) (y := ULift.up SSet.coherentIso.x₁)
    (fun e ↦ coherentIso_x₀_ne_x₁ (ULift.up_injective e)) _ _).1 h
  obtain ⟨Φ, hΦ, eΦ⟩ := CovDiagram.exists_classify_unit (liftProduct K J ≫ H)
  let r : K ⊗ J ⟶ K := fst K J
  obtain ⟨Ψ, -, hΨ, e⟩ := exists_pull (φ := coherentRealization.map r)
    (coherentIsoCylinder K).isCategoricalEquivalence_r
    (realization_fst_surjective SSet.coherentIso.x₀) Φ
  have key (x : J.obj (op (.mk 0))) {F' : CovDiagram (coherentRealization.obj K)} (hF' : F'.IsKan)
      (hx : lift (𝟙 _) (SSet.const (ULift.up x)) ≫ H =
        F'.classify (coherentRealizationAdjunction.unit.app K) hF') : HoEquiv F' Ψ := by
    let i : K ⟶ K ⊗ J := lift (𝟙 K) (SSet.const x)
    have hi : F' = Φ.pull (coherentRealization.map i) := by
      refine classify_unit_injective hF' (hΦ.pull _) ?_
      rw [CovDiagram.classify_pull _ _ _ hΦ]
      have hn : coherentRealizationAdjunction.unit.app K ≫
          simplicialNerveFunctor.map (coherentRealization.map i) =
            i ≫ coherentRealizationAdjunction.unit.app (K ⊗ J) :=
        (coherentRealizationAdjunction.unit.naturality i).symm
      rw [← hx]
      simp only [hn]
      rw [CovDiagram.classify_precomp, eΦ]
      rfl
    have hir : coherentRealization.map i ≫ coherentRealization.map r = 𝟙 _ := by
      rw [← Functor.map_comp, lift_fst, CategoryTheory.Functor.map_id]
    have h' := (e.pull (coherentRealization.map i)).symm
    rw [CovDiagram.pull_comp, hir, CovDiagram.pull_id, ← hi] at h'
    exact h'
  exact (key _ hF h₀).trans (key _ hG h₁).symm

end Unit

section Classify

variable {K : SSet.{u}} (g : K ⟶ simplicialNerveFunctor.obj B)
  (hg : SimplicialFunctor.IsGeometricEquivalence
    ((coherentRealizationAdjunction.homEquiv K B).symm g))
  (hs : Function.Surjective ((coherentRealizationAdjunction.homEquiv K B).symm g).obj)

private theorem classify_eq_unit (F : CovDiagram B) (hF : F.IsKan) :
    F.classify g hF = (F.pull ((coherentRealizationAdjunction.homEquiv K B).symm g)).classify
      (coherentRealizationAdjunction.unit.app K) (hF.pull _) := by
  have h : coherentRealizationAdjunction.unit.app K ≫
      simplicialNerveFunctor.map ((coherentRealizationAdjunction.homEquiv K B).symm g) = g := by
    exact (coherentRealizationAdjunction.homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ g)
  rw [CovDiagram.classify_pull _ _ _ hF]
  simp only [h]

include hg hs

/-- Diagrams with Kan values are equivalent in the homotopy category when the diagrams of spaces
that they classify are equivalent. -/
theorem HoEquiv.of_classify {F G : CovDiagram B} (hF : F.IsKan) (hG : G.IsKan)
    (h : AreHomotopic (F.classify g hF) (G.classify g hG)) : HoEquiv F G := by
  refine HoEquiv.of_pull hg hs hF hG (classify_unit_reflects (hF.pull _) (hG.pull _) ?_)
  rw [← classify_eq_unit g F hF, ← classify_eq_unit g G hG]
  exact h

/-- Every diagram of spaces has a cofibrant strict model with Kan values. -/
theorem exists_classify (b : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ spaces.{u}) :
    ∃ (Ψ : CovDiagram B) (_ : Ψ.IsCof) (hΨ : Ψ.IsKan), AreHomotopic (Ψ.classify g hΨ) b := by
  obtain ⟨Φ, hΦ, rfl⟩ := CovDiagram.exists_classify_unit b
  obtain ⟨Ψ, hC, hΨ, e⟩ := exists_pull hg hs Φ
  refine ⟨Ψ, hC, hΨ, ?_⟩
  rw [classify_eq_unit]
  exact e.classify (hΨ.pull _) hΦ _

end Classify

end

end HigherToposTheory.StrictDiagram
