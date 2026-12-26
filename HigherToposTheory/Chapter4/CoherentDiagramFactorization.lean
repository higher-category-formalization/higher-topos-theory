module

public import HigherToposTheory.Chapter1.EnrichedDiagramQuillenRestriction
public import HigherToposTheory.Chapter2.JoyalBergnerComparison
public import HigherToposTheory.Chapter1.EnrichedModelCategories
import HigherToposTheory.Chapter4.EnrichedChunkPathObject

/-!
# Factoring natural transformations on a coherent realization

For the fixed-target problem of HTT Remark 1.2.6.2, a span with pointwise
cofibrant apex can be made bifibrant by factoring its map into the product.
The factorization below uses the lifting property of the coherent realization
of the given simplicial set and SM7 in the original model category.
-/

public section

open CategoryTheory Category Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedFunctorCategory

namespace HigherToposTheory.CoherentDiagramFactorization

universe s a h

noncomputable section

attribute [local instance] kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  [ModelCategory A] {D : SmallSimplicialCategory.{s}}

/-- An enriched factorization whose two classes are tested in the original
target at each object of the index. -/
structure Factorization {F G : EnrichedFunctorCategory SSet.{s} D A} (f : F ⟶ G) where
  middle : EnrichedFunctorCategory SSet.{s} D A
  i : F ⟶ middle
  p : middle ⟶ G
  fac : i ≫ p = f
  trivial_i : ∀ x, trivialCofibrations A (component i x)
  fibration_p : ∀ x, Fibration (component p x)

section Pointwise

variable {F G : EnrichedFunctorCategory SSet.{s} D A} (f : F ⟶ G)

private abbrev pointFactor (x : D) :=
  factorizationData (trivialCofibrations A) (fibrations A) (component f x)

private abbrev comparison (x y : D) :=
  Functor.PullbackObjObj.ofHasPullback (eHomFunctor SSet.{s} A)
    (pointFactor f x).i (pointFactor f y).p

private def endpoints (x y : D) : (x ⟶[SSet.{s}] y) ⟶ (comparison f x y).pt :=
  (comparison f x y).isPullback.lift
    (F.toEnrichedFunctor.map x y ≫ eHomWhiskerLeft SSet.{s} _ (pointFactor f y).i)
    (G.toEnrichedFunctor.map x y ≫ eHomWhiskerRight SSet.{s} (pointFactor f x).p _) (by
      change (_ ≫ eHomWhiskerLeft SSet.{s} _ (pointFactor f y).i) ≫
          eHomWhiskerLeft SSet.{s} _ (pointFactor f y).p =
        (_ ≫ eHomWhiskerRight SSet.{s} (pointFactor f x).p _) ≫
          eHomWhiskerRight SSet.{s} (pointFactor f x).i _
      rw [assoc, ← eHomWhiskerLeft_comp, (pointFactor f y).fac,
        assoc, ← eHomWhiskerRight_comp, (pointFactor f x).fac]
      exact component_naturality f x y)

private abbrev Hom (x y : D) :=
  pullback (endpoints f x y) (comparison f x y).π

private abbrev baseMap (x y : D) : Hom f x y ⟶ (x ⟶[SSet.{s}] y) :=
  pullback.fst _ _

private abbrev middleMap (x y : D) :
    Hom f x y ⟶ ((pointFactor f x).Z ⟶[SSet.{s}] (pointFactor f y).Z) :=
  pullback.snd _ _

@[reassoc]
private theorem left_naturality (x y : D) :
    baseMap f x y ≫ F.toEnrichedFunctor.map x y ≫
        eHomWhiskerLeft SSet.{s} _ (pointFactor f y).i =
      middleMap f x y ≫ eHomWhiskerRight SSet.{s} (pointFactor f x).i _ := by
  have e := pullback.condition_assoc (f := endpoints f x y) (g := (comparison f x y).π)
    (comparison f x y).fst
  rw [endpoints, IsPullback.lift_fst, Functor.PullbackObjObj.π_fst] at e
  exact e

@[reassoc]
private theorem right_naturality (x y : D) :
    middleMap f x y ≫ eHomWhiskerLeft SSet.{s} _ (pointFactor f y).p =
      baseMap f x y ≫ G.toEnrichedFunctor.map x y ≫
        eHomWhiskerRight SSet.{s} (pointFactor f x).p _ := by
  have e := pullback.condition_assoc (f := endpoints f x y) (g := (comparison f x y).π)
    (comparison f x y).snd
  rw [endpoints, IsPullback.lift_snd, Functor.PullbackObjObj.π_snd] at e
  exact e.symm

private def homLift {K : SSet.{s}} {x y : D} (b : K ⟶ (x ⟶[SSet.{s}] y))
    (m : K ⟶ ((pointFactor f x).Z ⟶[SSet.{s}] (pointFactor f y).Z))
    (hi : (b ≫ F.toEnrichedFunctor.map x y) ≫ eHomWhiskerLeft SSet.{s} _ (pointFactor f y).i =
      m ≫ eHomWhiskerRight SSet.{s} (pointFactor f x).i _)
    (hp : m ≫ eHomWhiskerLeft SSet.{s} _ (pointFactor f y).p =
      (b ≫ G.toEnrichedFunctor.map x y) ≫ eHomWhiskerRight SSet.{s} (pointFactor f x).p _) :
    K ⟶ Hom f x y :=
  pullback.lift b m (by
    apply (comparison f x y).hom_ext
    · rw [assoc, assoc, endpoints, IsPullback.lift_fst, Functor.PullbackObjObj.π_fst]
      exact (assoc _ _ _).symm.trans hi
    · rw [assoc, assoc, endpoints, IsPullback.lift_snd, Functor.PullbackObjObj.π_snd]
      exact (assoc _ _ _).symm.trans hp.symm)

@[reassoc (attr := simp)]
private theorem homLift_base {K : SSet.{s}} {x y : D} (b m hi hp) :
    homLift f (K := K) (x := x) (y := y) b m hi hp ≫ baseMap f x y = b :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem homLift_middle {K : SSet.{s}} {x y : D} (b m hi hp) :
    homLift f (K := K) (x := x) (y := y) b m hi hp ≫ middleMap f x y = m :=
  pullback.lift_snd _ _ _

private def homId (x : D) : 𝟙_ SSet.{s} ⟶ Hom f x x :=
  homLift f (eId SSet.{s} x) (eId SSet.{s} (pointFactor f x).Z)
    (by rw [F.toEnrichedFunctor.map_id]; simp)
    (by rw [G.toEnrichedFunctor.map_id]; simp)

private def homComp (x y z : D) : Hom f x y ⊗ Hom f y z ⟶ Hom f x z := by
  refine homLift f
    ((baseMap f x y ⊗ₘ baseMap f y z) ≫ eComp SSet.{s} x y z)
    ((middleMap f x y ⊗ₘ middleMap f y z) ≫ eComp SSet.{s} _ _ _) ?_ ?_
  · simp only [assoc, F.toEnrichedFunctor.map_comp_assoc, tensorHom_comp_tensorHom_assoc]
    exact EnrichedChunkPathObject.Span.compose_naturality _ _ _ _ _ _ _
      (by rw [assoc]; exact left_naturality f x y)
      (by rw [assoc]; exact left_naturality f y z)
  · simp only [assoc, G.toEnrichedFunctor.map_comp_assoc, tensorHom_comp_tensorHom_assoc]
    exact EnrichedChunkPathObject.Span.compose_naturality _ _ _ _ _ _ _
      (by rw [assoc]; exact right_naturality f x y)
      (by rw [assoc]; exact right_naturality f y z)

private theorem homAssoc {B : Type*} [EnrichedCategory SSet.{s} B] {w x y z : B}
    {U V W : SSet.{s}} (a : U ⟶ (w ⟶[SSet.{s}] x)) (b : V ⟶ (x ⟶[SSet.{s}] y))
    (c : W ⟶ (y ⟶[SSet.{s}] z)) :
    (α_ U V W).inv ≫ (((a ⊗ₘ b) ≫ eComp SSet.{s} w x y) ⊗ₘ c) ≫ eComp SSet.{s} w y z =
      (a ⊗ₘ ((b ⊗ₘ c) ≫ eComp SSet.{s} x y z)) ≫ eComp SSet.{s} w x z := by
  nth_rw 1 [← comp_id c]
  nth_rw 2 [← comp_id a]
  rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
    id_tensorHom, ← associator_inv_naturality_assoc, e_assoc]

@[instance_reducible]
private def enrichment : EnrichedCategory SSet.{s} D where
  Hom := Hom f
  id := homId f
  comp := homComp f
  id_comp x y := by
    apply pullback.hom_ext <;>
      simp only [assoc, homComp, homLift_base, homLift_middle] <;>
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp] <;>
      simp only [homId, homLift_base, homLift_middle] <;>
      rw [tensorHom_def'_assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp, comp_id]
  comp_id x y := by
    apply pullback.hom_ext <;>
      simp only [assoc, homComp, homLift_base, homLift_middle] <;>
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp] <;>
      simp only [homId, homLift_base, homLift_middle] <;>
      rw [tensorHom_def_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id, comp_id]
  assoc w x y z := by
    apply pullback.hom_ext <;>
      simp only [assoc, homComp, homLift_base, homLift_middle] <;>
      rw [← tensorHom_id, ← id_tensorHom] <;>
      simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp, homLift_base, homLift_middle] <;>
      exact homAssoc _ _ _

private def factoredIndex : SmallSimplicialCategory.{s} :=
  @EnrichedCat.of _ _ _ D (enrichment f)

private def forgetFactors : factoredIndex f ⟶ D where
  obj x := x
  map := baseMap f
  map_id x := by change homId f x ≫ baseMap f x x = _; simp [homId]
  map_comp x y z := by change homComp f x y z ≫ baseMap f x z = _; simp [homComp]

private def middle : EnrichedFunctor SSet.{s} (factoredIndex f) A where
  obj x := (pointFactor f x).Z
  map := middleMap f
  map_id x := by change homId f x ≫ middleMap f x x = _; simp [homId]
  map_comp x y z := by change homComp f x y z ≫ middleMap f x z = _; simp [homComp]

private theorem forget_rlp (hA : PullbackComparisonModelAxiom (eHomFunctor SSet.{s} A)) :
    JoyalBergner.bergnerGenerators.rlp (forgetFactors f) := by
  apply (JoyalBergner.bergnerGenerators_rlp_iff _).2
  refine ⟨fun x ↦ ⟨x, rfl⟩, fun x y ↦ ?_⟩
  have hi := (mem_trivialCofibrations_iff _).1 (pointFactor f x).hi
  have hp := (fibration_iff _).2 (pointFactor f y).hp
  have ht := (hA _ _ (comparison f x y) hi.1 hp).2 (Or.inl hi.2)
  have hf : trivialFibrations SSet.{s} (baseMap f x y) :=
    (trivialFibrations SSet.{s}).of_isPullback (IsPullback.of_hasPullback _ _).flip ht
  have he : cofibrations SSet.{s} = monomorphisms SSet.{s} := by
    ext X Y g
    exact (cofibration_iff g).symm.trans (SSet.modelCategoryQuillen.cofibration_iff g)
  rw [← he, cofibrations_rlp]
  exact hf

end Pointwise

private def factorAlong
    {F G : EnrichedFunctorCategory SSet.{s} D A} (f : F ⟶ G)
    {C : SmallSimplicialCategory.{s}} (s : C ⟶ factoredIndex f) :
    Factorization ((restriction A (s ≫ forgetFactors f)).map f) := by
  let M := EnrichedFunctorCategory.of (s.comp SSet.{s} (middle f))
  let i : (restriction A (s ≫ forgetFactors f)).obj F ⟶ M :=
    homOfOrdinaryComponents (fun x ↦ (pointFactor f (s.obj x)).i) (by
      intro x y
      exact (assoc _ _ _).trans
        ((assoc _ _ _).trans ((s.map x y ≫= left_naturality f (s.obj x) (s.obj y)).trans
          (assoc _ _ _).symm)))
  let p : M ⟶ (restriction A (s ≫ forgetFactors f)).obj G :=
    homOfOrdinaryComponents (fun x ↦ (pointFactor f (s.obj x)).p) (by
      intro x y
      exact (assoc _ _ _).trans
        ((s.map x y ≫= right_naturality f (s.obj x) (s.obj y)).trans
          ((assoc _ _ _).symm.trans (assoc _ _ _).symm)))
  refine ⟨M, i, p, ordinaryComponent_ext (fun x ↦ ?_), ?_, ?_⟩
  · dsimp only [i, p]
    simp only [component_comp, component_homOfOrdinaryComponents, restriction_map_component]
    exact (pointFactor f (s.obj x)).fac
  · intro x
    rw [component_homOfOrdinaryComponents]
    exact (pointFactor f (s.obj x)).hi
  · intro x
    rw [component_homOfOrdinaryComponents]
    exact (fibration_iff _).2 (pointFactor f (s.obj x)).hp

omit [ModelCategory A] in
private theorem restriction_identity (D : SmallSimplicialCategory.{s}) :
    restriction A (𝟙 D) = 𝟭 (EnrichedFunctorCategory SSet.{s} D A) := by
  have ho (F : EnrichedFunctorCategory SSet.{s} D A) :
      (restriction A (𝟙 D)).obj F = F :=
    congrArg EnrichedFunctorCategory.of
      (EnrichedFunctor.ext SSet.{s} (fun _ ↦ rfl) (fun _ _ ↦ by
        change (𝟙 _ ≫ _) ≫ eqToHom _ = _
        simp only [eqToHom_refl, id_comp, comp_id]
        rfl))
  apply CategoryTheory.Functor.hext ho
  intro F G g
  have eqComponent {X Y : EnrichedFunctorCategory SSet.{s} D A} (e : X = Y) (x : D) :
      component (eqToHom e) x = eqToHom (congrArg (fun H ↦ H.toEnrichedFunctor.obj x) e) := by
    cases e
    simp
  have hm : (restriction A (𝟙 D)).map g ≫ eqToHom (ho G) = eqToHom (ho F) ≫ g := by
    apply ordinaryComponent_ext
    intro x
    rw [component_comp, component_comp, eqComponent, eqComponent, restriction_map_component]
    change component g x ≫ 𝟙 _ = 𝟙 _ ≫ component g x
    simp
  have heq : (restriction A (𝟙 D)).map g = eqToHom (ho F) ≫ g ≫ eqToHom (ho G).symm := by
    rw [← reassoc_of% hm, eqToHom_trans, eqToHom_refl, comp_id]
  rw [heq]
  exact (eqToHom_comp_heq (g ≫ eqToHom (ho G).symm) (ho F)).trans
    (comp_eqToHom_heq g (ho G).symm)

/-- An enriched transformation on a coherent realization factors by a
pointwise trivial cofibration followed by a pointwise fibration. The middle
diagram uses the same coherent index and the same target as the input. -/
def factor {K : SSet.{s}}
    {F G : EnrichedFunctorCategory SSet.{s} (coherentRealization.obj K) A} (f : F ⟶ G)
    (hA : PullbackComparisonModelAxiom (eHomFunctor SSet.{s} A)) : Factorization f := by
  let q := forgetFactors f
  let b := coherentRealization.map (initial.to K)
  have hb : HasLiftingProperty b q :=
    JoyalBergner.realization_llp_of_mono _ _ (forget_rlp f hA)
  have hI : IsInitial (coherentRealization.obj (⊥_ SSet.{s})) :=
    IsInitial.isInitialObj _ _ initialIsInitial
  let square : CommSq (hI.to (factoredIndex f)) b q (𝟙 _) :=
    ⟨hI.hom_ext _ _⟩
  let s := square.lift
  have hs : s ≫ q = 𝟙 _ := square.fac_right
  have result := factorAlong f s
  rwa [show s ≫ forgetFactors f = 𝟙 _ from hs, restriction_identity] at result

/-- A span of pointwise weak equivalences whose apex has pointwise
cofibrant values. All three diagrams take values in the original target. -/
structure CofibrantSpan {K : SSet.{s}}
    (F G : EnrichedFunctorCategory SSet.{s} (coherentRealization.obj K) A) where
  apex : EnrichedFunctorCategory SSet.{s} (coherentRealization.obj K) A
  left : apex ⟶ F
  right : apex ⟶ G
  cofibrant_apex : ∀ x, IsCofibrant (apex.toEnrichedFunctor.obj x)
  weak_left : ∀ x, WeakEquivalence (component left x)
  weak_right : ∀ x, WeakEquivalence (component right x)

/-- Factoring the joint map of a cofibrant span into the product makes its
apex pointwise bifibrant when the two endpoints are pointwise fibrant. -/
theorem CofibrantSpan.exists_pointwiseBifibrant {K : SSet.{s}}
    {F G : EnrichedFunctorCategory SSet.{s} (coherentRealization.obj K) A}
    (span : CofibrantSpan F G) (T : EnrichedTensors SSet.{s} A)
    (hA : PullbackComparisonModelAxiom (eHomFunctor SSet.{s} A))
    (hF : ∀ x, IsFibrant (F.toEnrichedFunctor.obj x))
    (hG : ∀ x, IsFibrant (G.toEnrichedFunctor.obj x)) :
    ∃ S : CofibrantSpan F G, ∀ x, IsFibrant (S.apex.toEnrichedFunctor.obj x) := by
  let C := coherentRealization.obj K
  let D := pair F G
  let atProduct (x : C) : Cone (D ⋙ evaluation x) :=
    (Cone.postcompose (pairComp F G (evaluation x)).inv).obj
      (BinaryFan.mk (prod.fst : F.toEnrichedFunctor.obj x ⨯ G.toEnrichedFunctor.obj x ⟶ _)
        prod.snd)
  let atLimit (x : C) : IsLimit (atProduct x) :=
    (IsLimit.postcomposeInvEquiv (pairComp F G (evaluation x)) _).symm (prodIsProd _ _)
  let (Y : A) : (eCoyoneda SSet.{s} Y).IsRightAdjoint :=
    (T.tensorParameterAdjunction Y).isRightAdjoint
  let P := pointwiseLimitCone D atProduct atLimit
  let hP := pointwiseLimitIsLimit D atProduct atLimit
  let c := BinaryFan.mk span.left span.right
  let m := hP.lift c
  let d := factor m hA
  let π₀ : P.pt ⟶ F := P.π.app ⟨WalkingPair.left⟩
  let π₁ : P.pt ⟶ G := P.π.app ⟨WalkingPair.right⟩
  have e₀ : m ≫ π₀ = span.left := hP.fac c ⟨WalkingPair.left⟩
  have e₁ : m ≫ π₁ = span.right := hP.fac c ⟨WalkingPair.right⟩
  have hleft : d.i ≫ (d.p ≫ π₀) = span.left := by rw [← assoc, d.fac, e₀]
  have hright : d.i ≫ (d.p ≫ π₁) = span.right := by rw [← assoc, d.fac, e₁]
  refine ⟨⟨d.middle, d.p ≫ π₀, d.p ≫ π₁, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    let : IsCofibrant (c.pt.toEnrichedFunctor.obj x) := span.cofibrant_apex x
    let := ((mem_trivialCofibrations_iff _).1 (d.trivial_i x)).1
    exact isCofibrant_of_cofibration (component d.i x)
  · intro x
    have h := congrArg (fun g ↦ component g x) hleft
    rw [component_comp] at h
    let := ((mem_trivialCofibrations_iff _).1 (d.trivial_i x)).2
    let := span.weak_left x
    exact weakEquivalence_of_precomp_of_fac h
  · intro x
    have h := congrArg (fun g ↦ component g x) hright
    rw [component_comp] at h
    let := ((mem_trivialCofibrations_iff _).1 (d.trivial_i x)).2
    let := span.weak_right x
    exact weakEquivalence_of_precomp_of_fac h
  · intro x
    let := hF x
    let := hG x
    have hProd : IsFibrant (P.pt.toEnrichedFunctor.obj x) := by
      change IsFibrant (F.toEnrichedFunctor.obj x ⨯ G.toEnrichedFunctor.obj x)
      exact isFibrant_of_fibration (prod.fst : _ ⟶ F.toEnrichedFunctor.obj x)
    let := hProd
    let := d.fibration_p x
    exact isFibrant_of_fibration (component d.p x)

end

end HigherToposTheory.CoherentDiagramFactorization
