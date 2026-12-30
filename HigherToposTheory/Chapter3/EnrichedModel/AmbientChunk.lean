module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedSmallObject
public import HigherToposTheory.Chapter3.EnrichedModel.ExcellentModelCategory
public import HigherToposTheory.Chapter1.RepleteEnrichedChunks
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import HigherToposTheory.Chapter1.EnrichedModelCategories
public import HigherToposTheory.Chapter1.ClosedSelfEnrichment

import all HigherToposTheory.Chapter1.EnrichedNaturalTransformations
import all HigherToposTheory.Chapter1.EnrichedDiagramLimits

/-!
# A combinatorial enriched model category is a chunk of itself

[HTT Example A.3.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=903), April 9, 2017,
printed p. 885. Let `S` be an excellent model category and `A` a combinatorial `S`-enriched model
category. Then `A` is a chunk of itself (Definition A.3.4.1); "this follows from the small object
argument".

The enriched small object argument (`EnrichedSmallObject.ofFamily`), applied to small sets of
generating trivial cofibrations and generating cofibrations, gives factorizations of all arrows
of `A`, functorial in the enriched sense, into a trivial cofibration followed by a fibration and
into a cofibration followed by a trivial fibration (`EnrichedSmallObject.chunkFactorizations`).
The tensored generators stay in the left classes because the tensor is a left Quillen bifunctor
and every object of `S` is cofibrant. Applied to the enriched family of product maps
`D(∗) → ∏ D(i)` and coproduct maps `∐ D(i) → D(∗)` of finite families `D`, the factorizations
become those of Definition A.3.4.1 (a) and (b) (`fanFactorization`, `cofanFactorization`).

* `isChunk_top_of_isCofibrant`: the statement for an enriching `S` all of whose objects are
  cofibrant, with the instances it uses.
* `isChunk_top`: **HTT Example A.3.4.4.**
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category Limits MonoidalCategory MorphismProperty
open HomotopicalAlgebra
open HigherToposTheory.EnrichedFunctorCategory

universe u v a h c w

noncomputable section

namespace HigherToposTheory.EnrichedSmallObject

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [BraidedCategory V] [MonoidalClosed V] [HasLimitsOfSize.{0, 0} V]
  {D : Type a} [Category.{h} D] [EnrichedOrdinaryCategory V D]

/-! ### Factorizations from small generating sets -/

section Generators

variable (T : EnrichedTensors V D) (R : EnrichedCotensors V D) [IsLocallyPresentable.{w} D]

/-- A small class of morphisms, as a family indexed by a type in `Type w`. -/
abbrev smallGeneratorFamily (K : MorphismProperty D) [IsSmall.{w} K] :=
  fun j : Shrink.{w} K.toSet ↦ K.homFamily ((equivShrink K.toSet).symm j)

omit [HasInitial V] [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [BraidedCategory V] [MonoidalClosed V] [HasLimitsOfSize.{0, 0} V]
  [EnrichedOrdinaryCategory V D] [IsLocallyPresentable.{w} D] in
/-- The family of a small class of morphisms has the same morphisms. -/
theorem ofHoms_smallGeneratorFamily (K : MorphismProperty D) [IsSmall.{w} K] :
    ofHoms (smallGeneratorFamily K) = K := by
  calc
    _ = ofHoms K.homFamily := by
      apply le_antisymm
      · rintro _ _ _ ⟨j⟩
        exact ofHoms.mk _
      · rintro _ _ _ ⟨j⟩
        have hj := ofHoms.mk (f := smallGeneratorFamily K) (equivShrink K.toSet j)
        change ofHoms (smallGeneratorFamily K)
          (K.homFamily ((equivShrink K.toSet).symm (equivShrink K.toSet j))) at hj
        erw [Equiv.symm_apply_apply] at hj
        exact hj
    _ = K := K.ofHoms_homFamily

include R in
/-- The enriched small object argument for a small set `K` of generators of a weak
factorization system `(P, Q)`, given that `P` contains the generators tensored by every
weight. -/
def ofGenerators (K P Q : MorphismProperty D) [IsSmall.{w} K]
    [IsWeakFactorizationSystem P Q] (hK : K.rlp = Q)
    (hcell : ∀ {A B : D} (i : A ⟶ B), K i → ∀ f : Arrows V D,
      P (T.coefficientMap i (squareWeight i f))) : EnrichedArrowFactorization V D P Q := by
  let i := smallGeneratorFamily K
  have hi : (ofHoms i).rlp = Q := (congrArg rlp (ofHoms_smallGeneratorFamily K)).trans hK
  have hl : (ofHoms i).rlp.llp = P := by rw [hi, llp_eq_of_wfs P Q]
  let F := ofFamily T R i fun j f ↦ by
    rw [hl]
    exact hcell _ ((equivShrink K.toSet).symm j).property f
  exact {
    middle := F.middle
    left := F.left
    right := F.right
    factors := F.factors
    left_mem f := hl ▸ F.left_mem f
    right_mem f := hi ▸ F.right_mem f
    left_natural := F.left_natural
    right_natural := F.right_natural }

variable (V D) in
/-- The two enriched functorial factorizations of a model category: (trivial cofibration,
fibration) and (cofibration, trivial fibration). -/
structure ChunkFactorizations [ModelCategory D] where
  /-- Factorizations into a trivial cofibration followed by a fibration. -/
  product : EnrichedArrowFactorization V D (trivialCofibrations D) (fibrations D)
  /-- Factorizations into a cofibration followed by a trivial fibration. -/
  coproduct : EnrichedArrowFactorization V D (cofibrations D) (trivialFibrations D)

include R in
/-- The enriched small object argument gives both enriched functorial factorizations of a
model category with small sets of generating cofibrations and trivial cofibrations, if the
tensor is model compatible and the weights are cofibrant. -/
def chunkFactorizations [ModelCategory V] [ModelCategory D] (hT : T.IsModelCompatible)
    (hV : ∀ X : V, IsCofibrant X) (I K : MorphismProperty D) [IsSmall.{w} I] [IsSmall.{w} K]
    (hI : I.rlp = trivialFibrations D) (hK : K.rlp = fibrations D) :
    ChunkFactorizations V D where
  product := ofGenerators T R K _ _ hK fun i hi f ↦ by
    have hc : trivialCofibrations D i := by
      rw [← fibrations_llp, ← hK]
      exact le_llp_rlp K _ hi
    have := hV (squareWeight i f)
    have hw := weightedCell_cofibration T hT i f hc.1
    exact ⟨hw.1, hw.2 hc.2⟩
  coproduct := ofGenerators T R I _ _ hI fun i hi f ↦ by
    have hc : cofibrations D i := by
      rw [← trivialFibrations_llp, ← hI]
      exact le_llp_rlp I _ hi
    have := hV (squareWeight i f)
    exact (weightedCell_cofibration T hT i f hc).1

end Generators

/-! ### Factorizations of enriched families of arrows -/

section Families

variable {C : Type c} [EnrichedCategory V C]

/-- A factorization of an enriched natural transformation, with the components of its legs in
the given classes. -/
structure FamilyFactorization (P Q : MorphismProperty D)
    {X Y : EnrichedFunctorCategory V C D} (f : X ⟶ Y) where
  middle : EnrichedFunctorCategory V C D
  left : X ⟶ middle
  right : middle ⟶ Y
  factors : left ≫ right = f
  left_mem (x : C) : P (component left x)
  right_mem (x : C) : Q (component right x)

set_option backward.isDefEq.respectTransparency false in
/-- An enriched arrow factorization factors every enriched family of arrows. -/
def EnrichedArrowFactorization.factorFamily {P Q : MorphismProperty D}
    (F : EnrichedArrowFactorization V D P Q)
    {X Y : EnrichedFunctorCategory V C D} (f : X ⟶ Y) :
    FamilyFactorization P Q f := by
  let m := (arrowFamily f).comp V F.middle
  let l : X ⟶ of m := homOfOrdinaryComponents (fun x ↦ F.left ((arrowFamily f).obj x))
    (fun x y ↦ by
      let H := arrowFamily f
      have h := congrArg (fun k ↦ H.map x y ≫ k) (F.left_natural (H.obj x) (H.obj y))
      simp only [← assoc] at h
      rw [arrowFamily_map_source f x y] at h
      exact h)
  let r : of m ⟶ Y := homOfOrdinaryComponents (fun x ↦ F.right ((arrowFamily f).obj x))
    (fun x y ↦ by
      let H := arrowFamily f
      have h := congrArg (fun k ↦ H.map x y ≫ k) (F.right_natural (H.obj x) (H.obj y))
      simp only [← assoc] at h
      rw [arrowFamily_map_target f x y] at h
      exact h)
  refine ⟨of m, l, r, ?_, ?_, ?_⟩
  · apply ordinaryComponent_ext
    intro x
    rw [component_comp]
    unfold l r
    erw [component_homOfOrdinaryComponents, component_homOfOrdinaryComponents, F.factors]
    exact originalArrow_arrowDiagram _
  · intro x
    unfold l
    erw [component_homOfOrdinaryComponents]
    exact F.left_mem _
  · intro x
    unfold r
    erw [component_homOfOrdinaryComponents]
    exact F.right_mem _

variable (n : ℕ)

section Product

variable (T : EnrichedTensors V D) [HasFiniteProducts D]
  (Y : Fin n → EnrichedFunctorCategory V C D)

/-- The chosen product of the values at an object. -/
def productAt (x : C) : Cone (Discrete.functor Y ⋙ evaluation x) :=
  Cone.mk (∏ᶜ fun j ↦ (Y j).toEnrichedFunctor.obj x)
    (Discrete.natTrans fun j ↦ Pi.π (fun k ↦ (Y k).toEnrichedFunctor.obj x) j.as)

/-- The chosen product of the values is a product. -/
def productAtIsLimit (x : C) : IsLimit (productAt n Y x) where
  lift s := Pi.lift fun j ↦ s.π.app ⟨j⟩
  fac s j := Pi.lift_comp_π (fun k ↦ s.π.app ⟨k⟩) j.as
  uniq s f hf := Pi.hom_ext f _ fun j ↦
    (hf ⟨j⟩).trans (Pi.lift_comp_π (fun k ↦ s.π.app ⟨k⟩) j).symm

/-- The product of a finite family of enriched functors, with the chosen ordinary product as its
value at each object; the terminal functor for the empty family. -/
def familyProduct : LimitCone (Discrete.functor Y) := by
  let (x : C) (B : D) :=
    (T.hasConicalLimit (Discrete.functor Y ⋙ evaluation x)).preservesLimit_eCoyoneda B
  exact ⟨pointwiseLimitCone _ (productAt n Y) (productAtIsLimit n Y),
    pointwiseLimitIsLimit _ _ _⟩

/-- The product map of an enriched family of cones. -/
def familyProductMap (X : EnrichedFunctorCategory V C D) (f : ∀ j, X ⟶ Y j) :
    X ⟶ (familyProduct n T Y).cone.pt :=
  (familyProduct n T Y).isLimit.lift (Cone.mk X (Discrete.natTrans fun j ↦ f j.as))

omit [HasInitial V] [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [BraidedCategory V] [MonoidalClosed V] [HasLimitsOfSize.{0, 0} V] in
/-- The projections of the product are the product projections. -/
theorem component_familyProduct_π (l : Fin n) (x : C) :
    component ((familyProduct n T Y).cone.π.app ⟨l⟩) x =
      Pi.π (fun k ↦ (Y k).toEnrichedFunctor.obj x) l := by
  unfold familyProduct
  simp only [pointwiseLimitCone]
  erw [component_homOfOrdinaryComponents]
  rfl

end Product

section Coproduct

variable (R : EnrichedCotensors V D) [HasFiniteCoproducts D]
  (Y : Fin n → EnrichedFunctorCategory V C D)

/-- The chosen coproduct of the values at an object. -/
def coproductAt (x : C) : Cocone (Discrete.functor Y ⋙ evaluation x) :=
  Cocone.mk (∐ fun j ↦ (Y j).toEnrichedFunctor.obj x)
    (Discrete.natTrans fun j ↦ Sigma.ι (fun k ↦ (Y k).toEnrichedFunctor.obj x) j.as)

/-- The chosen coproduct of the values is a coproduct. -/
def coproductAtIsColimit (x : C) : IsColimit (coproductAt n Y x) where
  desc s := Sigma.desc fun j ↦ s.ι.app ⟨j⟩
  fac s j := Sigma.ι_comp_desc (fun k ↦ s.ι.app ⟨k⟩) j.as
  uniq s f hf := Sigma.hom_ext f _ fun j ↦ (hf ⟨j⟩).trans
    (Sigma.ι_comp_desc (fun k ↦ s.ι.app ⟨k⟩) j).symm

/-- The coproduct of a finite family of enriched functors, with the chosen ordinary coproduct as
its value at each object; the initial functor for the empty family. -/
def familyCoproduct : ColimitCocone (Discrete.functor Y) := by
  let (x : C) (B : D) := R.preservesLimit_op (Discrete.functor Y ⋙ evaluation x) B
  exact ⟨pointwiseColimitCocone _ (coproductAt n Y) (coproductAtIsColimit n Y),
    pointwiseColimitIsColimit _ _ _⟩

/-- The coproduct map of an enriched family of cocones. -/
def familyCoproductMap (X : EnrichedFunctorCategory V C D) (f : ∀ j, Y j ⟶ X) :
    (familyCoproduct n R Y).cocone.pt ⟶ X :=
  (familyCoproduct n R Y).isColimit.desc (Cocone.mk X (Discrete.natTrans fun j ↦ f j.as))

omit [HasInitial V] [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [BraidedCategory V] [MonoidalClosed V] [HasLimitsOfSize.{0, 0} V] in
/-- The inclusions of the coproduct are the coproduct inclusions. -/
theorem component_familyCoproduct_ι (l : Fin n) (x : C) :
    component ((familyCoproduct n R Y).cocone.ι.app ⟨l⟩) x =
      Sigma.ι (fun k ↦ (Y k).toEnrichedFunctor.obj x) l := by
  unfold familyCoproduct
  simp only [pointwiseColimitCocone]
  erw [component_homOfOrdinaryComponents]
  rfl

end Coproduct

end Families

end HigherToposTheory.EnrichedSmallObject

/-! ### Example A.3.4.4 -/

namespace HigherToposTheory.EnrichedModel

open EnrichedChunk EnrichedSmallObject
open scoped EnrichedChunk

section Bridge

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [BraidedCategory V] [MonoidalClosed V] [HasLimitsOfSize.{0, 0} V]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]

omit [HasInitial V] [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [BraidedCategory V] [MonoidalClosed V] in
/-- The component of a leg is the component of the enriched natural transformation. -/
theorem leg_component_eq {J : Type} [SmallCategory J] {P : ObjectProperty A}
    {F G : EnrichedFunctor V (Families P J) A} (α : Leg V F G) (D : Families P J) :
    α.component V D = component (F := EnrichedFunctorCategory.of F)
      (G := EnrichedFunctorCategory.of G) α D := by
  unfold Leg.component component app EnrichedFunctorCategory.homEquiv
  rfl

omit [HasInitial V] [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [BraidedCategory V] [MonoidalClosed V] in
/-- A property of the component of an enriched natural transformation is a property of the
component of the leg. -/
theorem leg_component_mem {J : Type} [SmallCategory J] {P : ObjectProperty A}
    {F G : EnrichedFunctor V (Families P J) A} (W : MorphismProperty A) (α : Leg V F G)
    (D : Families P J)
    (h : W (component (F := EnrichedFunctorCategory.of F) (G := EnrichedFunctorCategory.of G)
      α D)) : W (α.component V D) := by
  rw [leg_component_eq]
  exact h

variable (V A) in
/-- Evaluation at the source of a fan, as an enriched functor on finite families. -/
abbrev fanSource (n : ℕ) :
    EnrichedFunctorCategory V (Families (⊤ : ObjectProperty A) (FanShape n)) A :=
  EnrichedFunctorCategory.of (EnrichedChunk.evaluation V ⊤ WithInitial.star)

variable (V A) in
/-- Evaluation at a branch of a fan. -/
abbrev fanBranch (n : ℕ) (l : Fin n) :
    EnrichedFunctorCategory V (Families (⊤ : ObjectProperty A) (FanShape n)) A :=
  EnrichedFunctorCategory.of (EnrichedChunk.evaluation V ⊤ (WithInitial.of (Discrete.mk l)))

variable (V A) in
/-- The arrows of a fan, as enriched natural transformations of evaluations. -/
abbrev fanArrow (n : ℕ) (l : Fin n) : fanSource V A n ⟶ fanBranch V A n l :=
  evaluationLeg V ⊤ (WithInitial.homTo (Discrete.mk l))

variable (V A) in
/-- Evaluation at the target of a cofan. -/
abbrev cofanTarget (n : ℕ) :
    EnrichedFunctorCategory V (Families (⊤ : ObjectProperty A) (CofanShape n)) A :=
  EnrichedFunctorCategory.of (EnrichedChunk.evaluation V ⊤ WithTerminal.star)

variable (V A) in
/-- Evaluation at a branch of a cofan. -/
abbrev cofanBranch (n : ℕ) (l : Fin n) :
    EnrichedFunctorCategory V (Families (⊤ : ObjectProperty A) (CofanShape n)) A :=
  EnrichedFunctorCategory.of (EnrichedChunk.evaluation V ⊤ (WithTerminal.of (Discrete.mk l)))

variable (V A) in
/-- The arrows of a cofan, as enriched natural transformations of evaluations. -/
abbrev cofanArrow (n : ℕ) (l : Fin n) : cofanBranch V A n l ⟶ cofanTarget V A n :=
  evaluationLeg V ⊤ (WithTerminal.homFrom (Discrete.mk l))

variable [ModelCategory A] (T : EnrichedTensors V A) (R : EnrichedCotensors V A)

/-- Definition A.3.4.1 (a) for `A` itself: the factorization of the product maps
`D(∗) → ∏ D(i)` of finite families, given by an enriched factorization of arrows. -/
def fanFactorization (F : EnrichedArrowFactorization V A (trivialCofibrations A) (fibrations A))
    (n : ℕ) : FanFactorization V (⊤ : ObjectProperty A) n :=
  let d := F.factorFamily (familyProductMap n T (fanBranch V A n) (fanSource V A n)
    (fanArrow V A n))
  { middle := d.middle.toEnrichedFunctor
    middle_mem _ := trivial
    left := d.left
    right l := d.right ≫ (familyProduct n T (fanBranch V A n)).cone.π.app ⟨l⟩
    factors D l := by
      change component (V := V) d.left D ≫ component (V := V)
        (d.right ≫ (familyProduct n T (fanBranch V A n)).cone.π.app ⟨l⟩) D = _
      rw [← component_comp, ← Category.assoc, d.factors]
      unfold familyProductMap
      rw [IsLimit.fac]
      exact evaluationLeg_component _ _ _ _
    trivialCofibration D := leg_component_mem _ _ _ (d.left_mem D)
    fibration D := by
      have h : Pi.lift (fun l : Fin n ↦ Leg.component V (d.right ≫
          (familyProduct n T (fanBranch V A n)).cone.π.app ⟨l⟩) D) = component d.right D := by
        apply Pi.hom_ext
        intro l
        erw [Pi.lift_comp_π]
        change component (V := V)
          (d.right ≫ (familyProduct n T (fanBranch V A n)).cone.π.app ⟨l⟩) D = _
        erw [component_comp, component_familyProduct_π]
        rfl
      exact h ▸ d.right_mem D }

/-- Definition A.3.4.1 (b) for `A` itself: the factorization of the coproduct maps
`∐ D(i) → D(∗)` of finite families, given by an enriched factorization of arrows. -/
def cofanFactorization
    (F : EnrichedArrowFactorization V A (cofibrations A) (trivialFibrations A)) (n : ℕ) :
    CofanFactorization V (⊤ : ObjectProperty A) n :=
  let d := F.factorFamily (familyCoproductMap n R (cofanBranch V A n) (cofanTarget V A n)
    (cofanArrow V A n))
  { middle := d.middle.toEnrichedFunctor
    middle_mem _ := trivial
    left l := (familyCoproduct n R (cofanBranch V A n)).cocone.ι.app ⟨l⟩ ≫ d.left
    right := d.right
    factors D l := by
      change component (V := V)
        ((familyCoproduct n R (cofanBranch V A n)).cocone.ι.app ⟨l⟩ ≫ d.left) D ≫
          component (V := V) d.right D = _
      rw [← component_comp, Category.assoc, d.factors]
      unfold familyCoproductMap
      rw [IsColimit.fac]
      exact evaluationLeg_component _ _ _ _
    cofibration D := by
      have h : Sigma.desc (fun l : Fin n ↦ Leg.component V
          ((familyCoproduct n R (cofanBranch V A n)).cocone.ι.app ⟨l⟩ ≫ d.left) D) =
            component d.left D := by
        apply Sigma.hom_ext
        intro l
        erw [Sigma.ι_comp_desc]
        change component (V := V)
          ((familyCoproduct n R (cofanBranch V A n)).cocone.ι.app ⟨l⟩ ≫ d.left) D = _
        erw [component_comp, component_familyCoproduct_ι]
        rfl
      exact h ▸ d.left_mem D
    trivialFibration D := leg_component_mem _ _ _ (d.right_mem D) }

include T R in
/-- Enriched functorial factorizations of the arrows of `A` make `A` a chunk of itself. -/
theorem isChunk_top_of_chunkFactorizations (F : ChunkFactorizations V A) :
    IsChunk V (⊤ : ObjectProperty A) :=
  ⟨fun n ↦ ⟨fanFactorization T F.product n⟩, fun n ↦ ⟨cofanFactorization R F.coproduct n⟩⟩

end Bridge

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [ModelCategory S]
  [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S]

/-- **HTT Example A.3.4.4**, for an enriching model category `S` all of whose objects are
cofibrant: a combinatorial `S`-enriched model category `A` is a chunk of itself. The
factorizations are given by the enriched small object argument for small sets of generating
cofibrations and trivial cofibrations of `A`. -/
theorem isChunk_top_of_isCofibrant [HasInitial S]
    [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
    [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
    [BraidedCategory S] [MonoidalClosed S] (hS : ∀ X : S, IsCofibrant X)
    {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A) :
    IsChunk S (⊤ : ObjectProperty A) := by
  obtain ⟨T⟩ := hAe.tensored
  obtain ⟨R⟩ := hAe.cotensored
  have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff R).1 (hAe.tensor T)
  have := hA.isLocallyPresentable
  obtain ⟨I, hIs, hI⟩ := hA.exists_generatingCofibrations
  obtain ⟨K, hKs, hK⟩ := hA.exists_generatingTrivialCofibrations
  have hIr : I.rlp = trivialFibrations A := by
    rw [← rlp_weakSaturation.{w}, ← hI, cofibrations_rlp]
  have hKr : K.rlp = fibrations A := by
    rw [← rlp_weakSaturation.{w}, ← hK, trivialCofibrations_rlp]
  exact isChunk_top_of_chunkFactorizations T R (chunkFactorizations T R hT hS I K hIr hKr)

/-- **HTT Example A.3.4.4.** Let `S` be an excellent model category and `A` a combinatorial
`S`-enriched model category. Then `A` is a chunk of itself (Definition A.3.4.1): the product maps
and the coproduct maps of finite families in `A` have enriched functorial factorizations. The
factorizations are given by the enriched small object argument. -/
theorem isChunk_top [SymmetricCategory S] (hS : IsExcellentModelCategory S)
    {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]
    (hA : IsCombinatorialModelCategory.{w} A) (hAe : IsEnrichedModelCategory S A) :
    IsChunk S (⊤ : ObjectProperty A) := by
  have := hS.isLocallyPresentable
  let : MonoidalClosed S := ((monoidalClosed_iff_tensorLeft_isLeftAdjoint S).2
    IsMonoidalModelCategory.tensorLeft_isLeftAdjoint).some
  have : ∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X) := fun X ↦
    have := hS.preservesColimits_tensorLeft X
    have := preservesColimitsOfSize_shrink.{0, w, 0, w} (tensorLeft X)
    inferInstance
  have : ∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X) := fun X ↦
    have := hS.preservesColimits_tensorRight X
    have := preservesColimitsOfSize_shrink.{0, w, 0, w} (tensorRight X)
    inferInstance
  exact isChunk_top_of_isCofibrant hS.allCofibrant hA hAe

end HigherToposTheory.EnrichedModel
