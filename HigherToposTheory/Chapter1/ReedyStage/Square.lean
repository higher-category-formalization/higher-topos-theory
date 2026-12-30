module

public import HigherToposTheory.Chapter1.HomotopyPushout
import all HigherToposTheory.Chapter1.HomotopyPushout
public import HigherToposTheory.Chapter1.NerveJoin
public import HigherToposTheory.Chapter1.ReedyFactorizationNerve
public import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
public import HigherToposTheory.Chapter2.JoyalModelCategory
public import Mathlib.CategoryTheory.Join.Basic

/-!
# The original Reedy stage square

The restricted slices and the original maps into the lower and enlarged stages.
-/

@[expose] public section

section

open CategoryTheory Limits
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

namespace HigherToposTheory.ReedyCategory.GoodFiltration

universe u

variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

theorem no_earlier_identity_factorization :
    IsEmpty (F.EarlierFactorization β (𝟙 (F.adjoined β))) := by
  refine ⟨fun T ↦ ?_⟩
  obtain ⟨S, hl, hr⟩ := exists_left_right_of_nonempty ⟨T⟩
  let i := S.leftLeg
  let p := S.rightLeg
  have hip : i ≫ p = 𝟙 _ := S.fac
  obtain ⟨d, _, hd⟩ := hasUniqueLiftingProperty_iff.mp
    ((R.factorizationSystem.left_iff i).mp hl p hr)
    (f := i) (g := p) ⟨rfl⟩
  have hpi : p ≫ i = 𝟙 _ :=
    (hd _ ⟨by simp [← Category.assoc, hip], by simp [Category.assoc, hip]⟩).trans
      (hd _ ⟨Category.comp_id _, Category.id_comp _⟩).symm
  let : IsIso i := ⟨⟨p, hip, hpi⟩⟩
  obtain ⟨h, _⟩ := R.iso_eqToHom i
  have h₁ : F.earlier β S.mid := S.property
  rw [← h] at h₁
  simp [earlier] at h₁

abbrev Lower := (F.earlier β).FullSubcategory
abbrev Stage := (F.atStage β).FullSubcategory

abbrev Incoming := ObjectProperty.FullSubcategory (fun X : Over (F.adjoined β) ↦ F.earlier β X.left)
abbrev Outgoing := ObjectProperty.FullSubcategory (fun X : Under (F.adjoined β) ↦ F.earlier β X.right)

def lowerToStage : F.Lower β ⥤ F.Stage β :=
  ObjectProperty.ιOfLE (fun _ h ↦ le_of_lt h)

def incomingMid : F.Incoming β ⥤ F.Lower β where
  obj X := ⟨X.obj.left, X.property⟩
  map k := ObjectProperty.homMk k.hom.left

def outgoingMid : F.Outgoing β ⥤ F.Lower β where
  obj X := ⟨X.obj.right, X.property⟩
  map k := ObjectProperty.homMk k.hom.right

def compAcross : CategoryTheory.Prod.fst (F.Incoming β) (F.Outgoing β) ⋙ F.incomingMid β ⟶
    CategoryTheory.Prod.snd (F.Incoming β) (F.Outgoing β) ⋙ F.outgoingMid β where
  app X := ObjectProperty.homMk (X.1.obj.hom ≫ X.2.obj.hom)
  naturality X Y k := by
    apply ObjectProperty.hom_ext
    change k.1.hom.left ≫ Y.1.obj.hom ≫ Y.2.obj.hom =
      (X.1.obj.hom ≫ X.2.obj.hom) ≫ k.2.hom.right
    rw [← Category.assoc, Over.w, Category.assoc, Under.w]

def lowerJoinFunctor : Join (F.Incoming β) (F.Outgoing β) ⥤ F.Lower β :=
  Join.mkFunctor (F.incomingMid β) (F.outgoingMid β) (F.compAcross β)

abbrev Star := ULift.{u} (Fin 1)

def stageStar : F.Stage β := ⟨F.adjoined β, (F.atStage_iff β _).2 (.inr rfl)⟩

def starFunctor : Star.{u} ⥤ F.Stage β :=
  (Functor.const Star.{u}).obj (F.stageStar β)

def incomingStage : F.Incoming β ⥤ F.Stage β := F.incomingMid β ⋙ F.lowerToStage β
def outgoingStage : F.Outgoing β ⥤ F.Stage β := F.outgoingMid β ⋙ F.lowerToStage β

def incomingLeg : CategoryTheory.Prod.fst (F.Incoming β) Star.{u} ⋙ F.incomingStage β ⟶
    CategoryTheory.Prod.snd (F.Incoming β) Star.{u} ⋙ F.starFunctor β where
  app X := ObjectProperty.homMk X.1.obj.hom
  naturality X Y k := by
    apply ObjectProperty.hom_ext
    exact (Over.w k.1.hom).trans (Category.comp_id _).symm

def intoStarFunctor : Join (F.Incoming β) Star.{u} ⥤ F.Stage β :=
  Join.mkFunctor (F.incomingStage β) (F.starFunctor β) (F.incomingLeg β)

def outgoingLeg : CategoryTheory.Prod.fst Star.{u} (F.Outgoing β) ⋙ F.starFunctor β ⟶
    CategoryTheory.Prod.snd Star.{u} (F.Outgoing β) ⋙ F.outgoingStage β where
  app X := ObjectProperty.homMk X.2.obj.hom
  naturality X Y k := by
    apply ObjectProperty.hom_ext
    exact (Category.id_comp _).trans (Under.w k.2.hom).symm

def throughStarApp (X : Join (F.Incoming β) Star.{u}) (A : F.Outgoing β) :
    (F.intoStarFunctor β).obj X ⟶ (F.outgoingStage β).obj A :=
  match X with
  | .left B => ObjectProperty.homMk (B.obj.hom ≫ A.obj.hom)
  | .right _ => ObjectProperty.homMk A.obj.hom

def throughStarLeg :
    CategoryTheory.Prod.fst (Join (F.Incoming β) Star.{u}) (F.Outgoing β) ⋙ F.intoStarFunctor β ⟶
    CategoryTheory.Prod.snd (Join (F.Incoming β) Star.{u}) (F.Outgoing β) ⋙ F.outgoingStage β where
  app X := F.throughStarApp β X.1 X.2
  naturality X Y k := by
    let motive := fun {U V : Join (F.Incoming β) Star.{u}} (g : U ⟶ V) =>
      ∀ {A B : F.Outgoing β} (l : A ⟶ B),
        (F.intoStarFunctor β).map g ≫ F.throughStarApp β V B =
          F.throughStarApp β U A ≫ (F.outgoingStage β).map l
    refine Join.homInduction (P := @motive) ?_ ?_ ?_ k.1 k.2
    · intro X Y k A B l
      apply ObjectProperty.hom_ext
      change k.hom.left ≫ Y.obj.hom ≫ B.obj.hom =
        (X.obj.hom ≫ A.obj.hom) ≫ l.hom.right
      rw [← Category.assoc, Over.w, Category.assoc, Under.w]
    · intro X Y k A B l
      apply ObjectProperty.hom_ext
      exact (Category.id_comp _).trans (Under.w l.hom).symm
    · intro X Y A B l
      apply ObjectProperty.hom_ext
      change X.obj.hom ≫ B.obj.hom = (X.obj.hom ≫ A.obj.hom) ≫ l.hom.right
      rw [Category.assoc, Under.w]

def stageJoinFunctor : Join (Join (F.Incoming β) Star.{u}) (F.Outgoing β) ⥤ F.Stage β :=
  Join.mkFunctor (F.intoStarFunctor β) (F.outgoingStage β) (F.throughStarLeg β)

def insertStar : Join (F.Incoming β) (F.Outgoing β) ⥤
    Join (Join (F.Incoming β) Star.{u}) (F.Outgoing β) :=
  Join.mapPair (Join.inclLeft _ _) (𝟭 _)

theorem joinFunctor_comm :
    F.insertStar β ⋙ F.stageJoinFunctor β = F.lowerJoinFunctor β ⋙ F.lowerToStage β := by
  apply CategoryTheory.Functor.ext
  case h_obj => intro X; cases X <;> rfl
  case h_map =>
    intro X Y k
    induction k using Join.homInduction with
    | left X Y k =>
      apply ObjectProperty.hom_ext
      change k.hom.left = (𝟙 _) ≫ k.hom.left ≫ (𝟙 _)
      simp
    | right X Y k =>
      apply ObjectProperty.hom_ext
      change k.hom.right = (𝟙 _) ≫ k.hom.right ≫ (𝟙 _)
      simp
    | edge X Y =>
      apply ObjectProperty.hom_ext
      change X.obj.hom ≫ Y.obj.hom = (𝟙 _) ≫ (X.obj.hom ≫ Y.obj.hom) ≫ (𝟙 _)
      simp

end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits HomotopicalAlgebra
open scoped Simplicial CategoryTheory.Prod HomotopicalAlgebra

namespace HigherToposTheory.ReedyCategory.GoodFiltration
universe u
noncomputable section

variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

abbrev incomingNerve := nerve (F.Incoming β)
abbrev outgoingNerve := nerve (F.Outgoing β)
abbrev joinWithoutStar := simplicialJoin (F.incomingNerve β) (F.outgoingNerve β)
abbrev joinWithStar := simplicialJoin (simplicialJoin (F.incomingNerve β) Δ[0]) (F.outgoingNerve β)

def insertSimplicialStar : F.joinWithoutStar β ⟶ F.joinWithStar β :=
  simplicialJoinBifunctor.map (simplicialJoinInl _ _ ×ₘ 𝟙 _)

def lowerJoinMap : F.joinWithoutStar β ⟶ nerve (F.Lower β) :=
  (nerveJoinIso _ _).inv ≫ nerveMap (F.lowerJoinFunctor β)

def stageJoinMap : F.joinWithStar β ⟶ nerve (F.Stage β) :=
  simplicialJoinBifunctor.map
    ((simplicialJoinBifunctor.map (𝟙 (F.incomingNerve β) ×ₘ (SSet.stdSimplex.isoNerve.{u} 0).hom) ≫
      (nerveJoinIso (F.Incoming β) Star.{u}).inv) ×ₘ 𝟙 (F.outgoingNerve β)) ≫
    (nerveJoinIso _ _).inv ≫ nerveMap (F.stageJoinFunctor β)

private theorem nerveMap_comp {A B C : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C] (f : A ⥤ B) (g : B ⥤ C) :
    nerveMap (f ⋙ g) = nerveMap f ≫ nerveMap g :=
  nerveFunctor.map_comp f.toCatHom g.toCatHom

private theorem insert_leg (A : Type u) [SmallCategory A] :
    simplicialJoinInl (nerve A) Δ[0] ≫
      simplicialJoinBifunctor.map (𝟙 (nerve A) ×ₘ (SSet.stdSimplex.isoNerve.{u} 0).hom) ≫
      (nerveJoinIso A Star.{u}).inv = nerveMap (Join.inclLeft A Star.{u}) := by
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  exact LeanFormalizations.Quasicategories.nerveJoinIso_inl A Star.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem nerveJoinIso_inv_naturality {A B C D : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    (f : A ⥤ C) (g : B ⥤ D) :
    simplicialJoinBifunctor.map (nerveMap f ×ₘ nerveMap g) ≫ (nerveJoinIso C D).inv =
      (nerveJoinIso A B).inv ≫ nerveMap (Join.mapPair f g) := by
  apply (cancel_epi (nerveJoinIso A B).hom).mp
  rw [Iso.hom_inv_id_assoc, ← Category.assoc]
  have h : nerveMap (Join.mapPair f g) ≫ (nerveJoinIso C D).hom =
      (nerveJoinIso A B).hom ≫ simplicialJoinBifunctor.map (nerveMap f ×ₘ nerveMap g) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_naturality f g
  rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem nerveMap_id (C : Type u) [SmallCategory C] :
    nerveMap (𝟭 C) = 𝟙 (nerve C) := nerveFunctor.map_id (Cat.of C)

set_option backward.isDefEq.respectTransparency false in
theorem stageSquare_comm :
    F.lowerJoinMap β ≫ nerveMap (F.lowerToStage β) =
      F.insertSimplicialStar β ≫ F.stageJoinMap β := by
  unfold lowerJoinMap insertSimplicialStar stageJoinMap
  simp only [Category.assoc]
  rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp]
  change _ = simplicialJoinBifunctor.map
    ((simplicialJoinInl _ _ ≫ _) ×ₘ (𝟙 _ ≫ 𝟙 _)) ≫ _
  rw [Category.id_comp, insert_leg, ← nerveMap_id (F.Outgoing β),
    ← Category.assoc (simplicialJoinBifunctor.map _),
    nerveJoinIso_inv_naturality (Join.inclLeft (F.Incoming β) Star.{u}) (𝟭 (F.Outgoing β))]
  rw [Category.assoc, ← nerveMap_comp, ← nerveMap_comp]
  rw [show Join.mapPair (Join.inclLeft (F.Incoming β) Star.{u}) (𝟭 (F.Outgoing β)) = F.insertStar β from rfl, joinFunctor_comm]

theorem stageSquare : CommSq (F.lowerJoinMap β) (F.insertSimplicialStar β)
    (nerveMap (F.lowerToStage β)) (F.stageJoinMap β) :=
  ⟨F.stageSquare_comm β⟩

def stageComparison :
    pushout (F.lowerJoinMap β) (F.insertSimplicialStar β) ⟶ nerve (F.Stage β) :=
  pushout.desc _ _ (F.stageSquare_comm β)

theorem homotopyPushout_of_stageComparison
    (h : SSet.categoricalEquivalences (F.stageComparison β)) :
    letI := joyalModelCategory.{u}
    IsHomotopyPushout (F.stageSquare β) := by
  let : HomotopicalAlgebra.ModelCategory SSet.{u} := joyalModelCategory.{u}
  let : Cofibration (F.insertSimplicialStar β) := by
    rw [cofibration_iff, joyalModelCategory_classes.{u}.1]
    let X := F.incomingNerve β
    let P := (Δ[0] : SSet.{u})
    let e := simplicialJoinRightUnitIso (E := ⊥_ SSet.{u}) initialIsInitial X
    have eq : e.hom ≫ simplicialJoinBifunctor.map (𝟙 X ×ₘ initial.to P) =
        simplicialJoinInl X P := by
      simp [e, simplicialJoinInl_naturality]
    let : Mono (simplicialJoinInl X P) := by
      rw [← eq]
      let : Mono (simplicialJoinBifunctor.map (𝟙 X ×ₘ initial.to P)) :=
        simplicialJoin_map_mono _ _
      infer_instance
    exact simplicialJoin_map_mono _ _
  intro S
  let Q := IsPushout.of_hasPushout (F.lowerJoinMap β) (F.insertSimplicialStar β)
  have hQ := isHomotopyPushout_of_isPushout Q (Or.inr joyalModelCategory_isLeftProper) S
  have hC : WeakEquivalence (F.stageComparison β) := by
    rw [weakEquivalence_iff, joyalModelCategory_classes.{u}.2.1]
    exact h
  have e : S.comparison (F.stageSquare β) = S.comparison Q.toCommSq ≫ F.stageComparison β := by
    apply pushout.hom_ext
    · simp [stageComparison]
    · simp [stageComparison]
  rw [e]
  infer_instance

end
end HigherToposTheory.ReedyCategory.GoodFiltration

end
