module

public import HigherToposTheory.Chapter5.DerivedQuillenEquivalences

import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter5.CoherentHomotopyFibers

/-!
# Changing the simplicial model structure without changing the weak equivalences

HTT Remark 4.2.4.5 (April 2017, PDF p. 276) says that the comparison map
`N((A^𝒞)°) ⟶ Fun(S, N(A°))` of Proposition 4.2.4.4 may be formed with the projective or with the
injective model structure on `A^𝒞`. The two structures have the same weak equivalences, and every
projective cofibration is an injective cofibration. This file proves the general statement behind
the remark. Let `C` be a simplicially enriched category with two simplicial model structures `P` and
`I` which have the same weak equivalences, such that every cofibration of `P` is a cofibration of
`I`. Then there is a categorical equivalence `N(C°_P) ⟶ N(C°_I)`. It is compatible, up to homotopy,
with every map `Φ` into an ∞-category which is defined on the nerve of the full subcategory of all
objects that are bifibrant for `P` or for `I`, and which inverts weak equivalences. Hence the
restriction of `Φ` to `N(C°_P)` is a categorical equivalence if and only if the restriction to
`N(C°_I)` is one.

The comparison map is treated in `Chapter4/DiagramModelStructureComparison.lean`. That file proves
the remark for the whole model category `A`, and for a full subcategory `W` of `A` if `W^𝒞` contains
projective cofibrant and injective fibrant replacements. It does not prove the remark for chunks as
defined in HTT Definition A.3.4.9, which gives the projective replacements only.

## Main definitions and results

- `WithModel C I`: the enriched category `C` with the model structure `I` on its underlying
  category.
- `EitherBifibrant C I`: the full subcategory of the objects which are bifibrant for the given model
  structure or for `I`.
- `exists_nerve_equivalence_and_weakEquivalence_of_modelStructures`: the equivalence `f`, with a
  weak equivalence from each `x` to `f x`.
- `exists_nerve_equivalence_of_modelStructures`: the equivalence and its compatibility with `Φ`.
- `categoricalEquivalences_restriction_iff`: the resulting equivalence of the two conditions.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open scoped Simplicial

noncomputable section

universe u v

namespace HigherToposTheory.ModelStructureChange

open SplitUniverseQuillen SplitUniverseQuillen.ObjectPresentation

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment V

variable (C : Type v) [EnrichedCategory V C]

/-- The enriched category `C`, with `I` as the model structure on its underlying category. -/
@[expose] def WithModel (_ : ModelCategory (U C)) : Type v := C

instance (I : ModelCategory (U C)) : EnrichedCategory V (WithModel C I) :=
  inferInstanceAs (EnrichedCategory V C)

instance (I : ModelCategory (U C)) : ModelCategory (U (WithModel C I)) := I

variable (I : ModelCategory (U C))

/-- The identity of `C`, as a functor to `C` with the model structure `I`. -/
@[expose] def toWithModel : EnrichedFunctor V C (WithModel C I) := EnrichedFunctor.id V C

/-- The identity of `C`, as a functor from `C` with the model structure `I`. -/
@[expose] def ofWithModel : EnrichedFunctor V (WithModel C I) C := EnrichedFunctor.id V C

private theorem forget_id_map {x y : U C} (f : x ⟶ y) : (EnrichedFunctor.id V C).forget.map f = f :=
  Category.comp_id (obj := V) _

private def identityAdjunction :
    (EnrichedFunctor.id V C).forget ⊣ (EnrichedFunctor.id V C).forget :=
  CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun (x : U C) (y : U C) ↦ Equiv.refl (x ⟶ y)
      homEquiv_naturality_left_symm := fun f g ↦ congrArg (· ≫ g) (forget_id_map C f).symm
      homEquiv_naturality_right := fun f g ↦ congrArg (f ≫ ·) (forget_id_map C g).symm }

private theorem identityAdjunction_homEquiv_symm (x y : U C) (f : x ⟶ y) :
    ((identityAdjunction C).homEquiv x y).symm f = f := by
  simp only [identityAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

private def identityEnrichedAdjunction :
    ObjectPresentation.Adjunction (EnrichedFunctor.id V C) (EnrichedFunctor.id V C) where
  counit := ⟨fun x ↦ eId V x, fun x y ↦ by
    have h : ((EnrichedFunctor.id V C).comp V (EnrichedFunctor.id V C)).map x y = 𝟙 _ :=
      Category.comp_id _
    rw [h]
    change (β_ (𝟙_ V) (x ⟶[V] y)).hom ≫ (𝟙 (x ⟶[V] y) ⊗ₘ eId V y) ≫ eComp V x y y =
      (eId V x ⊗ₘ 𝟙 (x ⟶[V] y)) ≫ eComp V x x y
    rw [id_tensorHom, tensorHom_id, ← cancel_epi (λ_ (x ⟶[V] y)).inv, e_id_comp,
      braiding_tensorUnit_left]
    simp⟩
  isIso_mate c d := by
    have h : mate (EnrichedFunctor.id V C) (EnrichedFunctor.id V C) c d (eId V d) = 𝟙 _ :=
      (Category.id_comp _).trans (eHomWhiskerLeft_id V (ForgetEnrichment.of V c)
        (ForgetEnrichment.of V d))
    exact h ▸ inferInstanceAs (IsIso (𝟙 (c ⟶[V] d)))

/-- The two identity functors are adjoint. -/
def adjunction : (toWithModel C I).forget ⊣ (ofWithModel C I).forget := identityAdjunction C

/-- The two identity functors are adjoint as enriched functors. -/
def enrichedAdjunction : ObjectPresentation.Adjunction (toWithModel C I) (ofWithModel C I) :=
  identityEnrichedAdjunction C

variable {C} [ModelCategory (U C)] {I}

section Quillen

variable (hcof : cofibrations (U C) ≤ letI := I; cofibrations (U C))
  (hW : weakEquivalences (U C) = letI := I; weakEquivalences (U C))

include hcof hW

/-- The identity is a left Quillen functor to `C` with the model structure `I`. -/
theorem isQuillenAdjunction : IsQuillenAdjunction (adjunction C I) where
  map_cofibration _ _ i hi := (forget_id_map C i).symm ▸ hcof _ hi
  map_trivialCofibration x y i hi :=
    (forget_id_map C i).symm ▸ ⟨hcof _ hi.1, (congrFun (congrFun (congrFun hW x) y) i).mp hi.2⟩

/-- The identity is a Quillen equivalence between the two model structures. -/
theorem isEquivalence_leftDerived :
    (isQuillenAdjunction hcof hW).leftDerived.IsEquivalence := by
  refine (isQuillenAdjunction hcof hW).left_isEquivalence_iff_criterion.2 fun x y _ _ s ↦ ?_
  rw [weakEquivalence_iff, weakEquivalence_iff]
  refine (iff_of_eq (congrFun (congrFun (congrFun hW x) y) s)).trans (iff_of_eq ?_)
  exact congrArg (letI := I; weakEquivalences (U C) (X := x) (Y := y))
    (identityAdjunction_homEquiv_symm C x y s).symm

end Quillen

variable (C I) in
/-- The full subcategory of the objects of `C` which are fibrant and cofibrant for the given model
structure, or fibrant and cofibrant for `I`. -/
@[expose] def EitherBifibrant : Type v :=
  FullSubcategory (T := C) fun x ↦ Bifibrant C x ∨ Bifibrant (WithModel C I) x

instance : EnrichedCategory V (EitherBifibrant C I) :=
  fullSubcategoryEnriched (T := C) fun x ↦ Bifibrant C x ∨ Bifibrant (WithModel C I) x

variable (C I) in
/-- The inclusion of `EitherBifibrant C I` into `C`. -/
@[expose] def eitherInclusion : EnrichedFunctor V (EitherBifibrant C I) C where
  obj := Subtype.val
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := (EnrichedFunctor.id V C).map_comp x.val y.val z.val

variable (C I) in
/-- The inclusion of the bifibrant objects of the given model structure. -/
@[expose] def firstInclusion : EnrichedFunctor V (BifibrantCategory C) (EitherBifibrant C I) where
  obj x := ⟨x.val, .inl x.property⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := (EnrichedFunctor.id V C).map_comp x.val y.val z.val

variable (C I) in
/-- The inclusion of the bifibrant objects of the model structure `I`. -/
@[expose] def secondInclusion :
    EnrichedFunctor V (BifibrantCategory (WithModel C I)) (EitherBifibrant C I) where
  obj x := ⟨x.val, .inr x.property⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := (EnrichedFunctor.id V C).map_comp x.val y.val z.val

/-- The map of simplicial nerves given by an enriched functor between two categories whose objects
lie in one universe. -/
@[expose] def enrichedNerveMap {E E' : Type v} [EnrichedCategory V E] [EnrichedCategory V E']
    (P : EnrichedFunctor V E E') : nerve E ⟶ nerve E' where
  app _ := ↾fun s ↦ s.comp V P
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro s
    exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _

variable (C I) in
/-- The enriched functor from the collage of the identity which is the inclusion on both blocks. -/
private def collageFunctor :
    EnrichedFunctor V (Collage (toWithModel C I)) (EitherBifibrant C I) where
  obj x := ⟨(foldFunctor (toWithModel C I)).obj x, by
    obtain ⟨c | d, h⟩ := x
    · exact .inl h
    · exact .inr h⟩
  map := (foldFunctor (toWithModel C I)).map
  map_id := (foldFunctor (toWithModel C I)).map_id
  map_comp := (foldFunctor (toWithModel C I)).map_comp

private theorem sourceInclusion_comp_collageFunctor :
    (sourceInclusion (toWithModel C I)).comp V (collageFunctor C I) = firstInclusion C I := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun a b ↦ ?_
  change (𝟙 _ ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _
  simp

private theorem targetInclusion_comp_collageFunctor :
    (targetInclusion (toWithModel C I)).comp V (collageFunctor C I) = secondInclusion C I := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun a b ↦ ?_
  change (𝟙 _ ≫ 𝟙 _) ≫ eqToHom _ = 𝟙 _
  simp

private theorem sourceMap_comp :
    (simplifyNerveLift (nerve (BifibrantCategory C))).inv ≫ sourceMap (toWithModel C I) ≫
      enrichedNerveMap (collageFunctor C I) = enrichedNerveMap (firstInclusion C I) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  exact (HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _).trans
    (congrArg (fun P ↦ EnrichedFunctor.comp V s P) sourceInclusion_comp_collageFunctor)

private theorem targetMap_comp :
    targetMap (toWithModel C I) ≫ enrichedNerveMap (collageFunctor C I) =
      (simplifyNerveLift (nerve (BifibrantCategory (WithModel C I)))).hom ≫
        enrichedNerveMap (secondInclusion C I) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  exact (HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _).trans
    (congrArg (fun P ↦ EnrichedFunctor.comp V s.down P) targetInclusion_comp_collageFunctor)

/-- A map `Φ` from the nerve of `EitherBifibrant C I` inverts weak equivalences if it sends every
edge whose underlying morphism is a weak equivalence of `C` to an equivalence. -/
@[expose] def InvertsWeakEquivalences {T : SSet.{max u v}} (Φ : nerve (EitherBifibrant C I) ⟶ T) :
    Prop :=
  ∀ ⦃x y : (nerve (EitherBifibrant C I)) _⦋0⦌⦄ (e : Edge x y),
    WeakEquivalence ((eitherInclusion C I).forget.map
      (homOfNerveEdge (C := U (EitherBifibrant C I)) e)) →
        IsIso (HomotopyCategory.homMk (e.map Φ))

private theorem weakEquivalence_withModel_iff
    (hW : weakEquivalences (U C) = letI := I; weakEquivalences (U C)) {x y : U C} (s : x ⟶ y) :
    WeakEquivalence s ↔ WeakEquivalence (C := U (WithModel C I)) (X := x) (Y := y) s :=
  (weakEquivalence_iff s).trans ((iff_of_eq (congrFun (congrFun (congrFun hW x) y) s)).trans
    (weakEquivalence_iff (C := U (WithModel C I)) (X := x) (Y := y) s).symm)

private theorem comp_regroup {X₀ X₁ X₂ X₃ X₄ X₅ : SSet.{v}} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂)
    (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) (k : X₄ ⟶ X₅) :
    a ≫ (b ≫ c) ≫ d ≫ k = (a ≫ b) ≫ (c ≫ d) ≫ k := by
  simp only [Category.assoc]

private theorem comp_regroup' {X₀ X₁ X₂ X₃ X₄ X₅ : SSet.{v}} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂)
    (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) (k : X₄ ⟶ X₅) :
    (a ≫ b) ≫ (c ≫ d) ≫ k = (a ≫ b ≫ c) ≫ d ≫ k := by
  simp only [Category.assoc]

section Comparison

variable (hC : IsSimplicialModelCategory.{u} (U C))
  (hI : IsSimplicialModelCategory.{u} (U (WithModel C I)))
  (hcof : cofibrations (U C) ≤ letI := I; cofibrations (U C))
  (hW : weakEquivalences (U C) = letI := I; weakEquivalences (U C))

include hC hI hcof hW

/-- Let `I` be a second simplicial model structure with the same weak equivalences and with more
cofibrations. Then there is a categorical equivalence `f : N(C°) ⟶ N(C°_I)` between the nerves of
the bifibrant objects of the two structures. Every `x` in `C°` has a weak equivalence to `f x`, and
`f` is compatible with every map `Φ` into an ∞-category which is defined on the objects bifibrant
for at least one of the two structures and inverts weak equivalences. -/
theorem exists_nerve_equivalence_and_weakEquivalence_of_modelStructures :
    ∃ f : nerve (BifibrantCategory C) ⟶ nerve (BifibrantCategory (WithModel C I)),
      categoricalEquivalences f ∧
        (∀ x : (nerve (BifibrantCategory C)) _⦋0⦌,
          ∃ s : ForgetEnrichment.of V (simplicialNerveVertexEquiv (U (BifibrantCategory C)) x).val ⟶
            ForgetEnrichment.of V (C := C) (simplicialNerveVertexEquiv
              (U (BifibrantCategory (WithModel C I))) (f.app _ x)).val, WeakEquivalence s) ∧
        ∀ {T : SSet.{max u v}} [T.Quasicategory]
          (Φ : nerve (EitherBifibrant C I) ⟶ T), InvertsWeakEquivalences Φ →
            AreHomotopic (enrichedNerveMap (firstInclusion C I) ≫ Φ)
              (f ≫ enrichedNerveMap (secondInclusion C I) ≫ Φ) := by
  let q := isQuillenAdjunction hcof hW
  let A := enrichedAdjunction C I
  have := isEquivalence_leftDerived hcof hW
  obtain ⟨f, g, ⟨K, hK⟩, -⟩ := exists_originalDerivedTransitions q A hC hI
  let e := simplifyNerveLift (nerve (BifibrantCategory C))
  let d := simplifyNerveLift (nerve (BifibrantCategory (WithModel C I)))
  refine ⟨e.inv ≫ f ≫ d.hom, ?_, fun x ↦ ?_, fun {T} _ Φ hΦ ↦ ?_⟩
  · have hf := categoricalEquivalences_of_isAssociatedLeft q A hC hI ⟨K, hK⟩
    exact ((categoricalEquivalences.cancel_left_of_respectsIso e.inv _).2
      ((categoricalEquivalences.cancel_right_of_respectsIso f d.hom).2 hf))
  · let M := correspondence (toWithModel C I)
    let R := enrichedNerveMap (collageFunctor C I)
    have hs : e.inv ≫ M.sourceInclusion ≫ R = enrichedNerveMap (firstInclusion C I) :=
      (congrArg (fun k ↦ e.inv ≫ k ≫ R) (correspondence_sourceInclusion _)).trans sourceMap_comp
    have ht : e.inv ≫ (f ≫ M.targetInclusion) ≫ R =
        (e.inv ≫ f ≫ d.hom) ≫ enrichedNerveMap (secondInclusion C I) := by
      refine (congrArg (fun k ↦ e.inv ≫ (f ≫ k) ≫ R) (correspondence_targetInclusion _)).trans ?_
      have h₁ := congrArg (fun k ↦ (e.inv ≫ f) ≫ k) (targetMap_comp (C := C) (I := I))
      simpa only [Category.assoc] using h₁
    have transport {a a' b b' : U C} (ha : a = a') (hb : b = b')
        (h : ∃ s : a ⟶ b, WeakEquivalence s) : ∃ s : a' ⟶ b', WeakEquivalence s := by
      subst ha hb
      exact h
    exact transport
      (congrArg (fun k ↦ (simplicialNerveVertexEquiv (U (EitherBifibrant C I)) (k.app _ x)).val) hs)
      (congrArg (fun k ↦ (simplicialNerveVertexEquiv (U (EitherBifibrant C I)) (k.app _ x)).val) ht)
      ⟨_, (weakEquivalence_withModel_iff hW _).2
        (weakEquivalence_of_cocartesianCylinder q A hC hI K hK (e.inv.app _ x))⟩
  · let M := correspondence (toWithModel C I)
    let Ψ : M.total ⟶ T := enrichedNerveMap (collageFunctor C I) ≫ Φ
    let H : SSet.Homotopy (M.sourceInclusion ≫ Ψ) ((f ≫ M.targetInclusion) ≫ Ψ) :=
      { h := K.hom ≫ Ψ
        h₀ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Ψ) K.atSource)
        h₁ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Ψ) K.atTarget)
        rel := ((Subcomplex.isInitialBot (X := _)).isInitialObj
          (tensorRight (Δ[1] : SSet.{max u v}))).hom_ext _ _ }
    have hH : AreHomotopic (M.sourceInclusion ≫ Ψ) ((f ≫ M.targetInclusion) ≫ Ψ) := by
      refine areHomotopic_of_forall_isIso H fun x ↦ ?_
      let k := (K.edge x).map (enrichedNerveMap (collageFunctor C I))
      have hk : IsIso (HomotopyCategory.homMk (k.map Φ)) := by
        refine hΦ k ?_
        have hw := weakEquivalence_of_cocartesianCylinder q A hC hI K hK x
        have h₁ : homOfNerveEdge (C := U (EitherBifibrant C I)) k =
            (collageFunctor C I).forget.map
              (homOfNerveEdge (C := U (Collage (toWithModel C I))) (K.edge x)) :=
          homOfNerveEdge_comp (collageFunctor C I) (K.edge x) k rfl
        have h₂ : (eitherInclusion C I).forget.map (homOfNerveEdge (C := U _) k) =
            (show (show U C from (foldFunctor (toWithModel C I)).forget.obj _) ⟶ _ from
              (foldFunctor (toWithModel C I)).forget.map
                (homOfNerveEdge (C := U (Collage (toWithModel C I))) (K.edge x))) :=
          (congrArg (eitherInclusion C I).forget.map h₁).trans (Category.comp_id (obj := V) _)
        exact (iff_of_eq (congrArg (fun m ↦ WeakEquivalence m) h₂)).2
          ((weakEquivalence_withModel_iff hW _).2 hw)
      have he : k.map Φ = Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x := by
        apply Edge.ext
        apply SSet.yonedaEquiv.symm.injective
        refine Eq.trans ?_ (simplicialHomotopy_component_yoneda H x).symm
        exact (SSet.yonedaEquiv_symm_comp (K.edge x).edge Ψ).symm.trans
          ((congrArg (· ≫ Ψ) (K.yonedaEquiv_symm_edge x)).trans (Category.assoc _ _ _))
      exact he ▸ hk
    have h := hH.comp_left e.inv
    have hs : e.inv ≫ M.sourceInclusion ≫ Ψ = enrichedNerveMap (firstInclusion C I) ≫ Φ := by
      refine (congrArg (fun k ↦ e.inv ≫ k ≫ Ψ) (correspondence_sourceInclusion _)).trans ?_
      rw [← sourceMap_comp]
      simp only [Category.assoc]
      rfl
    have ht : e.inv ≫ (f ≫ M.targetInclusion) ≫ Ψ =
        (e.inv ≫ f ≫ d.hom) ≫ enrichedNerveMap (secondInclusion C I) ≫ Φ := by
      refine (congrArg (fun k ↦ e.inv ≫ (f ≫ k) ≫ Ψ) (correspondence_targetInclusion _)).trans ?_
      have h₁ := congrArg (fun k ↦ (e.inv ≫ f) ≫ k ≫ Φ) (targetMap_comp (C := C) (I := I))
      exact (comp_regroup _ _ _ _ _).trans (h₁.trans (comp_regroup' _ _ _ _ _))
    exact ht ▸ hs ▸ h

/-- Let `I` be a second simplicial model structure with the same weak equivalences and with more
cofibrations. Then the nerves of the bifibrant objects of the two structures are categorically
equivalent, by a functor which is compatible with every map `Φ` into an ∞-category which is defined
on the objects bifibrant for at least one of the two structures and inverts weak equivalences. -/
theorem exists_nerve_equivalence_of_modelStructures :
    ∃ f : nerve (BifibrantCategory C) ⟶ nerve (BifibrantCategory (WithModel C I)),
      categoricalEquivalences f ∧ ∀ {T : SSet.{max u v}} [T.Quasicategory]
        (Φ : nerve (EitherBifibrant C I) ⟶ T), InvertsWeakEquivalences Φ →
          AreHomotopic (enrichedNerveMap (firstInclusion C I) ≫ Φ)
            (f ≫ enrichedNerveMap (secondInclusion C I) ≫ Φ) :=
  let ⟨f, hf, _, h⟩ := exists_nerve_equivalence_and_weakEquivalence_of_modelStructures
    hC hI hcof hW
  ⟨f, hf, h⟩

/-- **The principle of HTT Remark 4.2.4.5.** Let `Φ` be a map into an ∞-category which is defined on
the objects bifibrant for at least one of the two model structures and which inverts weak
equivalences. Its restriction to the bifibrant objects of one structure is a categorical equivalence
if and only if its restriction to the bifibrant objects of the other structure is one. -/
theorem categoricalEquivalences_restriction_iff {T : SSet.{max u v}} [T.Quasicategory]
    (Φ : nerve (EitherBifibrant C I) ⟶ T) (hΦ : InvertsWeakEquivalences Φ) :
    categoricalEquivalences (enrichedNerveMap (firstInclusion C I) ≫ Φ) ↔
      categoricalEquivalences (enrichedNerveMap (secondInclusion C I) ≫ Φ) := by
  obtain ⟨f, hf, h⟩ := exists_nerve_equivalence_of_modelStructures hC hI hcof hW
  have h' := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (h Φ hΦ)
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · exact categoricalEquivalences.of_precomp f _ hf (categoricalEquivalences_of_isoClass_eq h' hc)
  · exact categoricalEquivalences_of_isoClass_eq h'.symm
      (categoricalEquivalences.comp_mem _ _ hf hc)

end Comparison

end HigherToposTheory.ModelStructureChange
