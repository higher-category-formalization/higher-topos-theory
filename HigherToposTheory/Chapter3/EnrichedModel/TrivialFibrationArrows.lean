module

public import HigherToposTheory.Chapter3.EnrichedModel.ExcellentModelCategory
public import HigherToposTheory.Chapter3.EnrichedModel.HomotopyCategoryFunctor
public import HigherToposTheory.Chapter1.EnrichedModelCategories

/-!
# The enriched category of trivial fibrations

Let `S` be an excellent model category, enriched over itself by its internal hom. The proof
of [HTT Lemma A.3.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=912), April
2017, printed p. 894, uses that two strict enriched diagrams related by a natural weak
equivalence have the same class in `hCat_S`. This file has the case of diagrams in `S`
related by a natural trivial fibration.

For a small family of objects of `S`, the trivial fibrations between its members are the
objects of a small enriched category `trivialFibrationArrows`. Its mapping objects are the
pullbacks `[X, X'] ×_{[X, Y']} [Y, Y']`. The evaluation at the target is a weak equivalence
because `X` is cofibrant. The identities give a common section of both evaluations, so
the evaluations have the same class in `hCat_S`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory MonoidalClosed.enrichedOrdinaryCategorySelf

/-- The mapping object of the self-enrichment by internal homs. -/
local notation "⟪" X ", " Y "⟫" => EnrichedCategory.Hom X Y

section FullSubcategories

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]

/-- The index type of a family of objects of `V`, as the objects of the full enriched
subcategory of `V` on the family. -/
def SelfFull {ι : Type w} (_ : ι → V) : Type w := ι

instance {ι : Type w} (a : ι → V) : EnrichedCategory V (SelfFull a) where
  Hom i j := ⟪a i, a j⟫
  id i := eId V (a i)
  comp i j k := eComp V (a i) (a j) (a k)
  id_comp i j := e_id_comp V (a i) (a j)
  comp_id i j := e_comp_id V (a i) (a j)
  assoc i j k l := e_assoc V (a i) (a j) (a k) (a l)

/-- The small full enriched subcategory of `V` on a small family of objects. -/
def selfFull {ι : Type w} (a : ι → V) : EnrichedCat.{w, u, w} V := EnrichedCat.of V (SelfFull a)

/-- A diagram in `V` as a functor to the full subcategory on its values. -/
def selfFullCorestrict {C : EnrichedCat.{w, u, w} V} (F : EnrichedFunctor V C V) :
    C ⟶ selfFull F.obj where
  obj x := x
  map x y := F.map x y
  map_id x := F.map_id x
  map_comp x y z := F.map_comp x y z

/-- The action of a functor to a full subcategory, as a map to an internal hom of `V`. -/
def selfFullMap {C : EnrichedCat.{w, u, w} V} {ι : Type w} {a : ι → V} (F : C ⟶ selfFull a)
    (x y : C) : (x ⟶[V] y) ⟶ ⟪a (F.obj x), a (F.obj y)⟫ := F.map x y

/-- Reindexing a family gives a functor of full subcategories that is the identity on
mapping objects. -/
def selfFullReindex {ι κ : Type w} (a : ι → V) (o : κ → ι) :
    selfFull (fun k ↦ a (o k)) ⟶ selfFull a where
  obj k := o k
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp k l m := by
    change eComp V (a (o k)) (a (o l)) (a (o m)) ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V (a (o k)) (a (o l)) (a (o m))
    rw [id_tensorHom_id, Category.comp_id, Category.id_comp]

end FullSubcategories

section Arrows

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  [ModelCategory V] {ι : Type w} (a : ι → V)

/-- A trivial fibration between two members of a family of objects. -/
structure TrivialFibrationArrow : Type w where
  /-- The index of the source. -/
  source : ι
  /-- The index of the target. -/
  target : ι
  /-- The trivial fibration. -/
  hom : a source ⟶ a target
  fibration_hom : Fibration hom
  weakEquivalence_hom : WeakEquivalence hom

variable {a}

namespace TrivialFibrationArrow

/-- The object of commutative squares from `p` to `q`. -/
def squareObject (p q : TrivialFibrationArrow a) : V :=
  pullback (eHomWhiskerLeft V (a p.source) q.hom) (eHomWhiskerRight V p.hom (a q.target))

/-- The restriction of a square to the sources. -/
def onSource (p q : TrivialFibrationArrow a) : squareObject p q ⟶ ⟪a p.source, a q.source⟫ :=
  pullback.fst _ _

/-- The restriction of a square to the targets. -/
def onTarget (p q : TrivialFibrationArrow a) : squareObject p q ⟶ ⟪a p.target, a q.target⟫ :=
  pullback.snd _ _

@[reassoc]
theorem squares_condition (p q : TrivialFibrationArrow a) :
    onSource p q ≫ eHomWhiskerLeft V (a p.source) q.hom =
      onTarget p q ≫ eHomWhiskerRight V p.hom (a q.target) := pullback.condition

/-- A pair of maps that agree on the diagonal gives a map to the object of squareObject. -/
def squaresLift {p q : TrivialFibrationArrow a} {K : V} (f : K ⟶ ⟪a p.source, a q.source⟫)
    (g : K ⟶ ⟪a p.target, a q.target⟫)
    (h : f ≫ eHomWhiskerLeft V (a p.source) q.hom = g ≫ eHomWhiskerRight V p.hom (a q.target)) :
    K ⟶ squareObject p q := pullback.lift f g h

@[reassoc (attr := simp)]
theorem squaresLift_onSource {p q : TrivialFibrationArrow a} {K : V}
    (f : K ⟶ ⟪a p.source, a q.source⟫) (g : K ⟶ ⟪a p.target, a q.target⟫) (h) :
    squaresLift f g h ≫ onSource p q = f := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem squaresLift_onTarget {p q : TrivialFibrationArrow a} {K : V}
    (f : K ⟶ ⟪a p.source, a q.source⟫) (g : K ⟶ ⟪a p.target, a q.target⟫) (h) :
    squaresLift f g h ≫ onTarget p q = g := pullback.lift_snd _ _ _

theorem squares_hom_ext {p q : TrivialFibrationArrow a} {K : V} {f g : K ⟶ squareObject p q}
    (h₁ : f ≫ onSource p q = g ≫ onSource p q) (h₂ : f ≫ onTarget p q = g ≫ onTarget p q) :
    f = g := pullback.hom_ext h₁ h₂

theorem id_condition (p : TrivialFibrationArrow a) :
    eId V (a p.source) ≫ eHomWhiskerLeft V (a p.source) p.hom =
      eId V (a p.target) ≫ eHomWhiskerRight V p.hom (a p.target) := by
  have h₁ := eHomEquiv_comp V p.hom (𝟙 _)
  have h₂ := eHomEquiv_comp V (𝟙 _) p.hom
  simp only [Category.comp_id, eHomEquiv_id] at h₁
  simp only [Category.id_comp, eHomEquiv_id] at h₂
  simp only [eHomWhiskerRight, eHomWhiskerLeft, leftUnitor_inv_naturality_assoc,
    rightUnitor_inv_naturality_assoc, ← unitors_inv_equal, ← tensorHom_def_assoc,
    ← tensorHom_def'_assoc]
  exact h₂.symm.trans h₁

theorem comp_condition (p q r : TrivialFibrationArrow a) :
    ((onSource p q ⊗ₘ onSource q r) ≫ eComp V _ _ _) ≫ eHomWhiskerLeft V (a p.source) r.hom =
      ((onTarget p q ⊗ₘ onTarget q r) ≫ eComp V _ _ _) ≫ eHomWhiskerRight V p.hom (a r.target) := by
  have h := EnrichedFunctorCategory.eComp_middle (V := V) (X := a p.source) (Z := a r.target) q.hom
  calc
    _ = (onSource p q ⊗ₘ (onTarget q r ≫ eHomWhiskerRight V q.hom (a r.target))) ≫
          eComp V (a p.source) (a q.source) (a r.target) := by
      rw [← squares_condition, Category.assoc, eComp_eHomWhiskerLeft, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = ((onSource p q ≫ eHomWhiskerLeft V (a p.source) q.hom) ⊗ₘ onTarget q r) ≫
          eComp V (a p.source) (a q.target) (a r.target) := by
      rw [← Category.comp_id (onSource p q), ← tensorHom_comp_tensorHom_assoc, id_tensorHom, ← h,
        ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.comp_id]
    _ = _ := by
      rw [squares_condition, Category.assoc, eComp_eHomWhiskerRight, ← tensorHom_id,
        tensorHom_comp_tensorHom_assoc, Category.comp_id]

instance : EnrichedCategory V (TrivialFibrationArrow a) where
  Hom := squareObject
  id p := squaresLift (eId V _) (eId V _) (id_condition p)
  comp p q r := squaresLift _ _ (comp_condition p q r)
  id_comp p q := by
    apply squares_hom_ext
    · simp only [Category.assoc, squaresLift_onSource, ← tensorHom_id,
        tensorHom_comp_tensorHom_assoc, Category.id_comp]
      rw [tensorHom_def'_assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]
    · simp only [Category.assoc, squaresLift_onTarget, ← tensorHom_id,
        tensorHom_comp_tensorHom_assoc, Category.id_comp]
      rw [tensorHom_def'_assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]
  comp_id p q := by
    apply squares_hom_ext
    · simp only [Category.assoc, squaresLift_onSource, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, Category.id_comp]
      rw [tensorHom_def_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]
    · simp only [Category.assoc, squaresLift_onTarget, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, Category.id_comp]
      rw [tensorHom_def_assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]
  assoc p q r s := by
    apply squares_hom_ext
    · simp only [Category.assoc, squaresLift_onSource,
        ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
      rw [← Category.comp_id (onSource r s), ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
        ← associator_inv_naturality_assoc, e_assoc, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.comp_id]
    · simp only [Category.assoc, squaresLift_onTarget,
        ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
      rw [← Category.comp_id (onTarget r s), ← tensorHom_comp_tensorHom_assoc, tensorHom_id,
        ← associator_inv_naturality_assoc, e_assoc, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.comp_id]

theorem eId_onSource (p : TrivialFibrationArrow a) :
    eId V p ≫ onSource p p = eId V (a p.source) := squaresLift_onSource _ _ _

theorem eId_onTarget (p : TrivialFibrationArrow a) :
    eId V p ≫ onTarget p p = eId V (a p.target) := squaresLift_onTarget _ _ _

theorem eComp_onSource (p q r : TrivialFibrationArrow a) :
    eComp V p q r ≫ onSource p r = (onSource p q ⊗ₘ onSource q r) ≫
      eComp V (a p.source) (a q.source) (a r.source) := squaresLift_onSource _ _ _

theorem eComp_onTarget (p q r : TrivialFibrationArrow a) :
    eComp V p q r ≫ onTarget p r = (onTarget p q ⊗ₘ onTarget q r) ≫
      eComp V (a p.target) (a q.target) (a r.target) := squaresLift_onTarget _ _ _

theorem squaresLift_comp_onSource {p q r : TrivialFibrationArrow a} {K L : V}
    (f : K ⟶ ⟪a p.source, a q.source⟫) (g : K ⟶ ⟪a p.target, a q.target⟫) (h)
    (f' : L ⟶ ⟪a q.source, a r.source⟫) (g' : L ⟶ ⟪a q.target, a r.target⟫) (h') :
    (squaresLift f g h ⊗ₘ squaresLift f' g' h') ≫ eComp V p q r ≫ onSource p r =
      (f ⊗ₘ f') ≫ eComp V (a p.source) (a q.source) (a r.source) := by
  rw [eComp_onSource, tensorHom_comp_tensorHom_assoc, squaresLift_onSource, squaresLift_onSource]

theorem squaresLift_comp_onTarget {p q r : TrivialFibrationArrow a} {K L : V}
    (f : K ⟶ ⟪a p.source, a q.source⟫) (g : K ⟶ ⟪a p.target, a q.target⟫) (h)
    (f' : L ⟶ ⟪a q.source, a r.source⟫) (g' : L ⟶ ⟪a q.target, a r.target⟫) (h') :
    (squaresLift f g h ⊗ₘ squaresLift f' g' h') ≫ eComp V p q r ≫ onTarget p r =
      (g ⊗ₘ g') ≫ eComp V (a p.target) (a q.target) (a r.target) := by
  rw [eComp_onTarget, tensorHom_comp_tensorHom_assoc, squaresLift_onTarget, squaresLift_onTarget]

end TrivialFibrationArrow

open TrivialFibrationArrow

variable (a) in
/-- The small enriched category of trivial fibrations between members of a family. -/
def trivialFibrationArrows : EnrichedCat.{w, u, w} V := EnrichedCat.of V (TrivialFibrationArrow a)

variable (a) in
/-- Evaluation at the source. -/
def trivialFibrationSource : trivialFibrationArrows a ⟶ selfFull a where
  obj p := TrivialFibrationArrow.source p
  map p q := onSource p q
  map_id _ := squaresLift_onSource _ _ _
  map_comp _ _ _ := squaresLift_onSource _ _ _

variable (a) in
/-- Evaluation at the target. -/
def trivialFibrationTarget : trivialFibrationArrows a ⟶ selfFull a where
  obj p := TrivialFibrationArrow.target p
  map p q := onTarget p q
  map_id _ := squaresLift_onTarget _ _ _
  map_comp _ _ _ := squaresLift_onTarget _ _ _

/-- The identity of a member of the family. -/
def identityTrivialFibration (k : ι) : TrivialFibrationArrow a where
  source := k
  target := k
  hom := 𝟙 _
  fibration_hom := inferInstance
  weakEquivalence_hom := inferInstance

/-- A map between two members of the family as a square between their identities. -/
def identitySquare (k l : ι) : ⟪a k, a l⟫ ⟶
    squareObject (identityTrivialFibration (a := a) k) (identityTrivialFibration l) :=
  squaresLift (p := identityTrivialFibration k) (q := identityTrivialFibration l) (𝟙 _) (𝟙 _) (by
    change _ ≫ eHomWhiskerLeft V (a k) (𝟙 (a l)) = _ ≫ eHomWhiskerRight V (𝟙 (a k)) (a l)
    rw [eHomWhiskerLeft_id, eHomWhiskerRight_id])

theorem identitySquare_onSource (k l : ι) :
    identitySquare (a := a) k l ≫ onSource _ _ = 𝟙 _ := squaresLift_onSource _ _ _

theorem identitySquare_onTarget (k l : ι) :
    identitySquare (a := a) k l ≫ onTarget _ _ = 𝟙 _ := squaresLift_onTarget _ _ _

theorem identitySquare_id (k : ι) :
    eId V (a k) ≫ identitySquare (a := a) k k =
      squaresLift (eId V _) (eId V _) (id_condition _) := by
  apply squares_hom_ext
  · rw [Category.assoc, identitySquare_onSource, squaresLift_onSource]
    exact Category.comp_id _
  · rw [Category.assoc, identitySquare_onTarget, squaresLift_onTarget]
    exact Category.comp_id _

theorem identitySquare_comp (k l m : ι) :
    eComp V (a k) (a l) (a m) ≫ identitySquare (a := a) k m =
      (identitySquare (a := a) k l ⊗ₘ identitySquare (a := a) l m) ≫
        squaresLift _ _ (comp_condition _ _ _) := by
  apply squares_hom_ext
  · rw [Category.assoc, Category.assoc, identitySquare_onSource, squaresLift_onSource,
      tensorHom_comp_tensorHom_assoc, identitySquare_onSource, identitySquare_onSource]
    exact (Category.comp_id _).trans
      ((eq_whisker (id_tensorHom_id _ _) (eComp V (a k) (a l) (a m))).trans
        (Category.id_comp _)).symm
  · rw [Category.assoc, Category.assoc, identitySquare_onTarget, squaresLift_onTarget,
      tensorHom_comp_tensorHom_assoc, identitySquare_onTarget, identitySquare_onTarget]
    exact (Category.comp_id _).trans
      ((eq_whisker (id_tensorHom_id _ _) (eComp V (a k) (a l) (a m))).trans
        (Category.id_comp _)).symm

variable (a) in
/-- The common section of both evaluations, given by the identities. -/
def trivialFibrationIdentity : selfFull a ⟶ trivialFibrationArrows a where
  obj k := identityTrivialFibration k
  map k l := identitySquare k l
  map_id k := identitySquare_id k
  map_comp k l m := identitySquare_comp k l m

variable (a) in
theorem trivialFibrationIdentity_source :
    trivialFibrationIdentity a ≫ trivialFibrationSource a = 𝟙 (selfFull a) :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun k l ↦
    (Category.comp_id _).trans (identitySquare_onSource k l)

variable (a) in
theorem trivialFibrationIdentity_target :
    trivialFibrationIdentity a ≫ trivialFibrationTarget a = 𝟙 (selfFull a) :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun k l ↦
    (Category.comp_id _).trans (identitySquare_onTarget k l)

/-- A strict transformation of diagrams `P ⟶ Q` whose components are trivial fibrations
between members of the family gives a functor to the category of trivial fibrations. -/
def trivialFibrationClassify {C : EnrichedCat.{w, u, w} V} (P Q : C ⟶ selfFull a)
    (f : ∀ x, a (P.obj x) ⟶ a (Q.obj x)) (hf : ∀ x, Fibration (f x))
    (hw : ∀ x, WeakEquivalence (f x))
    (h : ∀ x y, selfFullMap P x y ≫
        eHomWhiskerLeft V (a (P.obj x)) (f y) =
      selfFullMap Q x y ≫
        eHomWhiskerRight V (f x) (a (Q.obj y))) :
    C ⟶ trivialFibrationArrows a where
  obj x := ⟨P.obj x, Q.obj x, f x, hf x, hw x⟩
  map x y := squaresLift (p := ⟨P.obj x, Q.obj x, f x, hf x, hw x⟩)
    (q := ⟨P.obj y, Q.obj y, f y, hf y, hw y⟩) (P.map x y) (Q.map x y) (h x y)
  map_id x := by
    let p : TrivialFibrationArrow a := ⟨P.obj x, Q.obj x, f x, hf x, hw x⟩
    apply squares_hom_ext
    · exact (Category.assoc _ _ _).trans ((whisker_eq _ (squaresLift_onSource _ _ _)).trans
        ((P.map_id x).trans (eId_onSource p).symm))
    · exact (Category.assoc _ _ _).trans ((whisker_eq _ (squaresLift_onTarget _ _ _)).trans
        ((Q.map_id x).trans (eId_onTarget p).symm))
  map_comp x y z := by
    let F (x : C) : TrivialFibrationArrow a := ⟨P.obj x, Q.obj x, f x, hf x, hw x⟩
    apply squares_hom_ext
    · refine (Category.assoc _ _ _).trans ((whisker_eq _ (squaresLift_onSource _ _ _)).trans
        ((P.map_comp x y z).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
      exact (squaresLift_comp_onSource (p := F x) (q := F y) (r := F z) _ _ _ _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((whisker_eq _ (squaresLift_onTarget _ _ _)).trans
        ((Q.map_comp x y z).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)))
      exact (squaresLift_comp_onTarget (p := F x) (q := F y) (r := F z) _ _ _ _ _ _).symm

theorem trivialFibrationClassify_source {C : EnrichedCat.{w, u, w} V} (P Q : C ⟶ selfFull a)
    (f : ∀ x, a (P.obj x) ⟶ a (Q.obj x)) (hf hw h) :
    trivialFibrationClassify P Q f hf hw h ≫ trivialFibrationSource a = P :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun _ _ ↦
    (Category.comp_id _).trans (squaresLift_onSource _ _ _)

theorem trivialFibrationClassify_target {C : EnrichedCat.{w, u, w} V} (P Q : C ⟶ selfFull a)
    (f : ∀ x, a (P.obj x) ⟶ a (Q.obj x)) (hf hw h) :
    trivialFibrationClassify P Q f hf hw h ≫ trivialFibrationTarget a = Q :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) fun _ _ ↦
    (Category.comp_id _).trans (squaresLift_onTarget _ _ _)

end Arrows

section Model

open TrivialFibrationArrow

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  [ModelCategory V] (hT : IsLeftQuillenBifunctor (curriedTensor V))

include hT in
/-- Mapping out of a cofibrant object preserves trivial fibrations. -/
theorem trivialFibration_eHomWhiskerLeft (X : V) [IsCofibrant X] {Y Z : V} (p : Y ⟶ Z)
    [Fibration p] [WeakEquivalence p] :
    Fibration (eHomWhiskerLeft V X p) ∧ WeakEquivalence (eHomWhiskerLeft V X p) := by
  have h : trivialFibrations V ((ihom X).map p) := by
    rw [← cofibrations_rlp]
    intro K L j hj
    have hj' : Cofibration (X ◁ j) := (hT.map_cofibration X j ((cofibration_iff j).2 hj)).1
    refine ((ihom.adjunction X).hasLiftingProperty_iff j p).1 ?_
    change HasLiftingProperty (X ◁ j) p
    infer_instance
  rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft]
  exact (mem_trivialFibrations_iff _).1 h

variable {ι : Type w} (a : ι → V)

include hT in
variable {a} in
/-- The restriction of squares between trivial fibrations to the targets is a base change of
a trivial fibration. -/
theorem weakEquivalence_onTarget (p q : TrivialFibrationArrow a) [IsCofibrant (a p.source)] :
    WeakEquivalence (onTarget p q) := by
  have := q.fibration_hom
  have := q.weakEquivalence_hom
  have h := (mem_trivialFibrations_iff _).2
    (trivialFibration_eHomWhiskerLeft hT (a p.source) q.hom)
  exact ((mem_trivialFibrations_iff _).1 (MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback _ (eHomWhiskerRight V p.hom (a q.target))) h)).2

variable [(weakEquivalences V).IsMonoidal]

include hT in
/-- The evaluation at the target is a weak equivalence of enriched categories. -/
theorem enrichedWeakEquivalences_trivialFibrationTarget (ha : ∀ k, IsCofibrant (a k)) :
    enrichedWeakEquivalences V (trivialFibrationTarget a) :=
  enrichedWeakEquivalences_of_surjective V _ (fun k ↦ ⟨identityTrivialFibration k, rfl⟩)
    fun p q ↦ have := ha (TrivialFibrationArrow.source p); weakEquivalence_onTarget hT p q

variable [ModelCategory (EnrichedCat.{w, u, w} V)]
  (hW : weakEquivalences (EnrichedCat.{w, u, w} V) = enrichedWeakEquivalences V)

include hT hW in
/-- The two evaluations of trivial fibrations have the same class in `hCat_S`. -/
theorem toHoEnrichedCat_map_trivialFibrationSource (ha : ∀ k, IsCofibrant (a k)) :
    (toHoEnrichedCat V).map (trivialFibrationSource a) =
      (toHoEnrichedCat V).map (trivialFibrationTarget a) := by
  let L := toHoEnrichedCat V
  have : IsIso (L.map (trivialFibrationTarget a)) := Localization.inverts L (weakEquivalences _) _
    (hW ▸ enrichedWeakEquivalences_trivialFibrationTarget hT a ha)
  have h₀ : L.map (trivialFibrationIdentity a) ≫ L.map (trivialFibrationTarget a) = 𝟙 _ := by
    rw [← L.map_comp, trivialFibrationIdentity_target, L.map_id]
  have h₁ : L.map (trivialFibrationTarget a) ≫ L.map (trivialFibrationIdentity a) = 𝟙 _ := by
    rw [← cancel_mono (L.map (trivialFibrationTarget a)), Category.assoc, h₀, Category.comp_id,
      Category.id_comp]
  calc
    _ = (L.map (trivialFibrationTarget a) ≫ L.map (trivialFibrationIdentity a)) ≫
        L.map (trivialFibrationSource a) := by rw [h₁, Category.id_comp]
    _ = _ := by
      rw [Category.assoc, ← L.map_comp (trivialFibrationIdentity a),
        trivialFibrationIdentity_source, L.map_id, Category.comp_id]

variable {a}

include hT hW in
/-- Two diagrams in a full subcategory of `V` on cofibrant objects that are related by a
strict natural trivial fibration have the same class in `hCat_S`. -/
theorem toHoEnrichedCat_map_eq_of_trivialFibration (ha : ∀ k, IsCofibrant (a k))
    {C : EnrichedCat.{w, u, w} V} (P Q : C ⟶ selfFull a)
    (f : ∀ x, a (P.obj x) ⟶ a (Q.obj x)) (hf : ∀ x, Fibration (f x))
    (hw : ∀ x, WeakEquivalence (f x))
    (h : ∀ x y, selfFullMap P x y ≫ eHomWhiskerLeft V (a (P.obj x)) (f y) =
      selfFullMap Q x y ≫ eHomWhiskerRight V (f x) (a (Q.obj y))) :
    (toHoEnrichedCat V).map P = (toHoEnrichedCat V).map Q := by
  rw [← trivialFibrationClassify_source P Q f hf hw h, Functor.map_comp,
    toHoEnrichedCat_map_trivialFibrationSource hT a hW ha, ← Functor.map_comp,
    trivialFibrationClassify_target]

end Model

end

end HigherToposTheory.EnrichedModel
