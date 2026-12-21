module

public import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
public import HigherToposTheory.Chapter1.FunctorSimplicialSets
public import HigherToposTheory.Chapter2.InnerFibrationsJoyal
public import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
public import LeanFormalizations.Quasicategories.TwistedArrow

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd hom_ext comp_lift lift_fst lift_snd
  lift_whiskerLeft)
open LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C D K L : SSet.{u}}

abbrev FunLeft (C D : SSet.{u}) : (functorSimplicialSet C D).Subcomplex :=
  fullSubcategory _ fun x ↦
    ∃ g : D ⟶ C, IsQuasicategoryLeftAdjoint
      (functorSimplicialSetVertexEquiv C D (HomotopyCategory.objEquiv x)) g

abbrev FunRight (D C : SSet.{u}) : (functorSimplicialSet D C).Subcomplex :=
  fullSubcategory _ fun x ↦
    ∃ f : C ⟶ D, IsQuasicategoryLeftAdjoint f
      (functorSimplicialSetVertexEquiv D C (HomotopyCategory.objEquiv x))

theorem leftQuasicategory [D.Quasicategory] : (FunLeft C D : SSet).Quasicategory := by
  let := functorSimplicialSet_quasicategory C D
  exact quasicategory_fullSubcategory _

theorem rightQuasicategory [C.Quasicategory] : (FunRight D C : SSet).op.Quasicategory := by
  let := functorSimplicialSet_quasicategory D C
  let : (FunRight D C : SSet).Quasicategory := quasicategory_fullSubcategory _
  exact HigherToposTheory.quasicategory_op

abbrev T (K : SSet.{u}) := (twistedArrow K).op

def Tmap (j : L ⟶ K) : T L ⟶ T K :=
  opFunctor.map (Functor.whiskerLeft twistedArrowOrdinal.op j)

@[simp] theorem Tmap_id (K : SSet.{u}) : Tmap (𝟙 K) = 𝟙 (T K) := by
  change opFunctor.map (twistedArrowOrdinal.op.whiskerLeft (NatTrans.id K)) = _
  rw [Functor.whiskerLeft_id]
  exact opFunctor.map_id (twistedArrow K)

@[simp] theorem Tmap_comp {M : SSet.{u}} (i : M ⟶ L) (j : L ⟶ K) :
    Tmap (i ≫ j) = Tmap i ≫ Tmap j := by
  rw [Tmap, Functor.whiskerLeft_comp, Functor.map_comp]
  rfl

def src (K : SSet.{u}) : T K ⟶ K.op := opFunctor.map (twistedArrowSource K)

def tgt (K : SSet.{u}) : T K ⟶ K :=
  opFunctor.map (twistedArrowTarget K) ≫ opFunctorCompOpFunctorIso.hom.app K

@[reassoc] theorem src_naturality (j : L ⟶ K) :
    Tmap j ≫ src K = src L ≫ opFunctor.map j := by
  rw [Tmap, src, src, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext1 d
  exact (j.naturality _).symm

@[reassoc] theorem tgt_naturality (j : L ⟶ K) :
    Tmap j ≫ tgt K = tgt L ≫ j := by
  have w : Functor.whiskerLeft twistedArrowOrdinal.op j ≫ twistedArrowTarget K =
      twistedArrowTarget L ≫ opFunctor.map j := by
    ext1 d
    obtain ⟨d⟩ := d
    apply ConcreteCategory.hom_ext
    intro a
    apply SSet.opObjEquiv.injective
    change K.map (AugmentedSimplexCategory.inr' d d).op
      (j.app (op (twistedArrowOrdinal.obj d)) a) =
      j.app (op d) (L.map (AugmentedSimplexCategory.inr' d d).op a)
    exact (j.naturality_apply _ a).symm
  unfold Tmap tgt
  rw [← Category.assoc, ← Functor.map_comp, w, Functor.map_comp, Category.assoc,
    ← Functor.comp_map, opFunctorCompOpFunctorIso.hom.naturality]
  rfl

def leftFamily (l : K ⟶ (FunLeft C D : SSet)) : C ⊗ K ⟶ D :=
  uncurry (l ≫ (FunLeft C D).ι)

def rightFamily (r : K ⟶ (FunRight D C : SSet).op) : D ⊗ K.op ⟶ C :=
  uncurry (opFunctor.map r ≫ opFunctorCompOpFunctorIso.hom.app _ ≫ (FunRight D C).ι)

@[reassoc] theorem leftFamily_naturality (l : K ⟶ (FunLeft C D : SSet)) (j : L ⟶ K) :
    leftFamily (j ≫ l) = (C ◁ j) ≫ leftFamily l := by
  rw [leftFamily, Category.assoc, uncurry_natural_left]
  rfl

@[reassoc] theorem rightFamily_naturality (r : K ⟶ (FunRight D C : SSet).op) (j : L ⟶ K) :
    rightFamily (j ≫ r) = (D ◁ opFunctor.map j) ≫ rightFamily r := by
  rw [rightFamily, Functor.map_comp, Category.assoc, uncurry_natural_left]
  rfl

/-- At the twisted-arrow vertex represented by a → b, the composite is gₐ fᵦ. -/
def composite (l : K ⟶ (FunLeft C D : SSet)) (r : K ⟶ (FunRight D C : SSet).op) :
    C ⊗ T K ⟶ C :=
  lift ((C ◁ tgt K) ≫ leftFamily l) (snd C (T K) ≫ src K) ≫ rightFamily r

theorem composite_naturality (l : K ⟶ (FunLeft C D : SSet))
    (r : K ⟶ (FunRight D C : SSet).op) (j : L ⟶ K) :
    composite (j ≫ l) (j ≫ r) = (C ◁ Tmap j) ≫ composite l r := by
  unfold composite
  rw [leftFamily_naturality, rightFamily_naturality, ← Category.assoc _ (_ ◁ _) _ ,
    lift_whiskerLeft, ← Category.assoc (C ◁ Tmap j), comp_lift]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, ← MonoidalCategory.whiskerLeft_comp_assoc,
      tgt_naturality]
  · simp only [Category.assoc, lift_snd, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      src_naturality]

private abbrev point : SSet.{u} := Δ[0]

def twistedPoint : point.{u} ⟶ T point.{u} :=
  SSet.const (opObjEquiv.symm ((stdSimplex.objEquiv).symm
    (SimplexCategory.const _ ⦋0⦌ 0)))

def atPoint (X : SSet.{u}) {P : SSet.{u}} (a : point ⟶ P) : X ⟶ X ⊗ P :=
  lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X ≫ a)

@[simp] theorem atPoint_fst (X : SSet.{u}) {P : SSet.{u}} (a : point ⟶ P) :
    atPoint X a ≫ fst X P = 𝟙 X := lift_fst _ _

@[reassoc] theorem atPoint_whisker (X : SSet.{u}) {P Q : SSet.{u}}
    (a : point ⟶ P) (j : P ⟶ Q) :
    atPoint X a ≫ (X ◁ j) = atPoint X (a ≫ j) := by
  simp only [atPoint, lift_whiskerLeft, Category.assoc]

private def opPoint : point.{u} ⟶ point.{u}.op := (stdSimplex.opIso ⦋0⦌).inv

private theorem twistedPoint_src : twistedPoint.{u} ≫ src point = opPoint :=
  (stdSimplex.isTerminalObj₀.isTerminalObj opFunctor).hom_ext _ _

private theorem twistedPoint_tgt : twistedPoint.{u} ≫ tgt point = 𝟙 point :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

def leftAt (l : K ⟶ (FunLeft C D : SSet)) (a : point ⟶ K) : C ⟶ D :=
  atPoint C a ≫ leftFamily l

def rightAt (r : K ⟶ (FunRight D C : SSet).op) (a : point ⟶ K) : D ⟶ C :=
  atPoint D (opPoint ≫ opFunctor.map a) ≫ rightFamily r

@[reassoc] theorem leftAt_comp (l : K ⟶ (FunLeft C D : SSet)) (j : L ⟶ K)
    (a : point ⟶ L) : leftAt (j ≫ l) a = leftAt l (a ≫ j) := by
  simp only [leftAt, leftFamily_naturality, ← Category.assoc, atPoint_whisker]

@[reassoc] theorem rightAt_comp (r : K ⟶ (FunRight D C : SSet).op) (j : L ⟶ K)
    (a : point ⟶ L) : rightAt (j ≫ r) a = rightAt r (a ≫ j) := by
  simp only [rightAt, rightFamily_naturality, ← Category.assoc, atPoint_whisker,
    Functor.map_comp]

theorem composite_at (l : K ⟶ (FunLeft C D : SSet))
    (r : K ⟶ (FunRight D C : SSet).op) (a : point ⟶ K) :
    atPoint C (twistedPoint ≫ Tmap a) ≫ composite l r = leftAt l a ≫ rightAt r a := by
  unfold composite leftAt rightAt
  rw [← Category.assoc, comp_lift, ← Category.assoc _ (C ◁ tgt K),
    atPoint_whisker, Category.assoc twistedPoint, tgt_naturality, ← Category.assoc twistedPoint,
    twistedPoint_tgt, Category.id_comp]
  rw [← Category.assoc (atPoint C a ≫ leftFamily l), show atPoint D
    (opPoint ≫ opFunctor.map a) = lift (𝟙 D)
      (stdSimplex.isTerminalObj₀.from D ≫ opPoint ≫ opFunctor.map a) by
        rfl, comp_lift]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, Category.comp_id]
  · rw [lift_snd, ← Category.assoc (atPoint C _), atPoint, lift_snd]
    simp only [Category.assoc, src_naturality]
    rw [← Category.assoc twistedPoint, twistedPoint_src]
    have h : atPoint C a ≫ leftFamily l ≫ stdSimplex.isTerminalObj₀.from D =
        stdSimplex.isTerminalObj₀.from C := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [lift_snd]
    simpa only [Category.assoc] using congrArg (· ≫ opPoint ≫ opFunctor.map a) h.symm

theorem intervalFace_whiskerRight {X Y : SSet.{u}} (b : X ⟶ Y) (i : Fin 2) :
    IntervalCorrespondence.intervalFace X i ≫ (b ▷ (Δ[1] : SSet.{u})) =
      b ≫ IntervalCorrespondence.intervalFace Y i := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalFace]
  · simp [IntervalCorrespondence.intervalFace, SSet.comp_const]

structure Families (C D K : SSet.{u}) where
  left : K ⟶ (FunLeft C D : SSet)
  right : K ⟶ (FunRight D C : SSet).op
  unitFamily : SSet.Homotopy (fst C (T K)) (composite left right)

def Families.unit (p : Families C D K) (a : point ⟶ K) :
    AdjunctionUnitTransformation (leftAt p.left a) (rightAt p.right a) :=
  let b := atPoint C (twistedPoint ≫ Tmap a)
  { h := (b ▷ (Δ[1] : SSet.{u})) ≫ p.unitFamily.h
    h₀ := by
      change IntervalCorrespondence.intervalFace C 0 ≫ _ = 𝟙 C
      rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
      exact (congrArg (b ≫ ·) p.unitFamily.h₀).trans (atPoint_fst _ _)
    h₁ := by
      change IntervalCorrespondence.intervalFace C 1 ≫ _ = _
      rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
      exact (congrArg (b ≫ ·) p.unitFamily.h₁).trans (composite_at p.left p.right a)
    rel := by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨⟨_, h⟩, _⟩
      exact False.elim h }

def Families.restrict (p : Families C D K) (j : L ⟶ K) : Families C D L where
  left := j ≫ p.left
  right := j ≫ p.right
  unitFamily :=
    { h := ((C ◁ Tmap j) ▷ (Δ[1] : SSet.{u})) ≫ p.unitFamily.h
      h₀ := by
        change IntervalCorrespondence.intervalFace (C ⊗ T L) 0 ≫ _ = _
        rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
        exact (congrArg ((C ◁ Tmap j) ≫ ·) p.unitFamily.h₀).trans
          (CartesianMonoidalCategory.whiskerLeft_fst _ _)
      h₁ := by
        change IntervalCorrespondence.intervalFace (C ⊗ T L) 1 ≫ _ = _
        rw [← Category.assoc, intervalFace_whiskerRight, Category.assoc]
        exact (congrArg ((C ◁ Tmap j) ≫ ·) p.unitFamily.h₁).trans
          (composite_naturality p.left p.right j).symm
      rel := by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨_, h⟩, _⟩
        exact False.elim h }

theorem Families.unit_restrict_h (p : Families C D K) (j : L ⟶ K)
    (a : point ⟶ L) : ((p.restrict j).unit a).h = (p.unit (a ≫ j)).h := by
  change (_ ▷ (Δ[1] : SSet.{u})) ≫ (_ ▷ _) ≫ _ = _
  rw [← MonoidalCategory.comp_whiskerRight_assoc, atPoint_whisker,
    Category.assoc twistedPoint, ← Tmap_comp]
  rfl

def IsUniversalUnit [C.Quasicategory] (f : C ⟶ D) (g : D ⟶ C)
    (h : C ⊗ Δ[1] ⟶ C) : Prop :=
  ∃ η : AdjunctionUnitTransformation f g, η.h = h ∧ η.IsUnit

def Families.IsPointwiseUnit [C.Quasicategory] (p : Families C D K) : Prop :=
  ∀ a : point ⟶ K, IsUniversalUnit (leftAt p.left a) (rightAt p.right a) (p.unit a).h

theorem Families.isPointwiseUnit_restrict [C.Quasicategory] {p : Families C D K}
    (hp : p.IsPointwiseUnit) (j : L ⟶ K) : (p.restrict j).IsPointwiseUnit := by
  intro a
  change IsUniversalUnit (leftAt (j ≫ p.left) a) (rightAt (j ≫ p.right) a)
    ((p.restrict j).unit a).h
  rw [unit_restrict_h, leftAt_comp, rightAt_comp]
  exact hp _

theorem Families.adjoint_at [C.Quasicategory] [D.Quasicategory] {p : Families C D K}
    (hp : p.IsPointwiseUnit) (a : point ⟶ K) :
    IsQuasicategoryLeftAdjoint (leftAt p.left a) (rightAt p.right a) := by
  obtain ⟨η, _, hη⟩ := hp a
  exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η, hη⟩

theorem Families.ext_of_maps {p q : Families C D K}
    (hl : p.left = q.left) (hr : p.right = q.right) (hu : p.unitFamily.h = q.unitFamily.h) :
    p = q := by
  cases p
  cases q
  cases hl
  cases hr
  congr 1
  exact SSet.RelativeMorphism.Homotopy.ext hu

theorem Families.restrict_id (p : Families C D K) : p.restrict (𝟙 K) = p := by
  apply Families.ext_of_maps
  · exact Category.id_comp _
  · exact Category.id_comp _
  · change ((C ◁ Tmap (𝟙 K)) ▷ (Δ[1] : SSet.{u})) ≫ p.unitFamily.h = p.unitFamily.h
    rw [Tmap_id, whiskerLeft_id, id_whiskerRight, Category.id_comp]

theorem Families.restrict_comp {M : SSet.{u}} (p : Families C D K)
    (i : M ⟶ L) (j : L ⟶ K) :
    (p.restrict j).restrict i = p.restrict (i ≫ j) := by
  apply Families.ext_of_maps
  · exact (Category.assoc _ _ _).symm
  · exact (Category.assoc _ _ _).symm
  · change (_ ▷ (Δ[1] : SSet.{u})) ≫ (_ ▷ _) ≫ _ =
      ((C ◁ Tmap (i ≫ j)) ▷ (Δ[1] : SSet.{u})) ≫ p.unitFamily.h
    rw [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp,
      Tmap_comp]

def Paired (C D : SSet.{u}) [C.Quasicategory] : SSet.{u} where
  obj n := { p : Families C D (stdSimplex.obj n.unop) // p.IsPointwiseUnit }
  map f := ↾fun p ↦ ⟨p.val.restrict (stdSimplex.map f.unop),
    p.val.isPointwiseUnit_restrict p.property _⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    change p.val.restrict (stdSimplex.map (𝟙 n.unop)) = p.val
    rw [SSet.stdSimplex.{u}.map_id, Families.restrict_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    change p.val.restrict (stdSimplex.map (g.unop ≫ f.unop)) =
      (p.val.restrict (stdSimplex.map f.unop)).restrict (stdSimplex.map g.unop)
    rw [Functor.map_comp, Families.restrict_comp]

def leftEndpoint (C D : SSet.{u}) [C.Quasicategory] : Paired C D ⟶ (FunLeft C D : SSet) where
  app n := ↾fun p ↦ SSet.yonedaEquiv p.val.left
  naturality {n m} f := by
    apply ConcreteCategory.hom_ext
    intro p
    exact (SSet.yonedaEquiv_naturality _ _).symm

def rightEndpoint (C D : SSet.{u}) [C.Quasicategory] :
    Paired C D ⟶ (FunRight D C : SSet).op where
  app n := ↾fun p ↦ SSet.yonedaEquiv p.val.right
  naturality {n m} f := by
    apply ConcreteCategory.hom_ext
    intro p
    exact (SSet.yonedaEquiv_naturality _ _).symm

theorem leftEndpoint_app_yoneda [C.Quasicategory] {n : SimplexCategory}
    (p : (Paired C D).obj (op n)) :
    SSet.yonedaEquiv.symm ((leftEndpoint C D).app _ p) = p.val.left :=
  Equiv.symm_apply_apply _ _

theorem rightEndpoint_app_yoneda [C.Quasicategory] {n : SimplexCategory}
    (p : (Paired C D).obj (op n)) :
    SSet.yonedaEquiv.symm ((rightEndpoint C D).app _ p) = p.val.right :=
  Equiv.symm_apply_apply _ _

/-- For the proposed proof, the extension theorem for the actual right endpoint. -/
def RightBoundaryFilling (C D : SSet.{u}) [C.Quasicategory] : Prop :=
  ∀ n : ℕ, HasLiftingProperty (SSet.boundary n : (Δ[n] : SSet.{u}).Subcomplex).ι
    (rightEndpoint C D)

/-- The corresponding extension theorem over the actual left endpoint. -/
def LeftBoundaryFilling (C D : SSet.{u}) [C.Quasicategory] : Prop :=
  ∀ n : ℕ, HasLiftingProperty (SSet.boundary n : (Δ[n] : SSet.{u}).Subcomplex).ι
    (leftEndpoint C D)

end

end HigherToposTheory.AdjointFunctorCategories
