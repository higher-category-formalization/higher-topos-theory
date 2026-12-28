module

public import HigherToposTheory.Chapter7.BoundedHypercoverInitiality
public import HigherToposTheory.Chapter7.DerivedHypercoverColimit
import all HigherToposTheory.Chapter7.DerivedHypercoverColimit
import all HigherToposTheory.Chapter7.BoundedHypercoverInitiality

/-!
# The full, split and bounded diagrams of hypercover spaces

The split inclusion preserves the actual augmentation and the completed mapping
fibers. Each vertex of the bounded full subcomplex has a decoded splitting,
so the bounded restriction factors through the same split diagram.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.DerivedHypercoverColimit

open LeanFormalizations.Quasicategories
open HypercoverIndex CoherentHypercoverIndex HypercoverInitiality

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

/-- The full enriched inclusion keeps the literal augmentation and forgets its split property. -/
@[expose] def splitInclusion :
    EnrichedFunctor SSet.{u} (Index (ObjectClass.split J X)) (Index (ObjectClass.all J X)) where
  obj a := ⟨a.obj, a.property.1⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := (Category.comp_id _).trans
    (Category.id_comp _ |>.symm.trans (congrArg (· ≫ _) (id_tensorHom_id _ _).symm))

/-- The split subcategory uses exactly the same completed fibers. -/
@[expose] def completedSplitInclusion :
    EnrichedFunctor SSet.{u} (KanIndex (ObjectClass.split J X)) (KanIndex (ObjectClass.all J X)) :=
  enrichedFunctorTransport exInfinity splitInclusion

@[simp]
theorem completedSplitInclusion_map (a b : KanIndex (ObjectClass.split J X)) :
    completedSplitInclusion.map a b = 𝟙 _ :=
  exInfinity.map_id _

/-- The literal split subcategory map on coherent nerves. -/
def splitNerveInclusion :
    SimplicialNerve (KanIndex (ObjectClass.split J X)) ⟶
      SimplicialNerve (KanIndex (ObjectClass.all J X)) :=
  SimplicialNerve.map completedSplitInclusion

theorem toKan_restrict_split :
    completedSplitInclusion.comp SSet.{u} (toKan (A := ObjectClass.all J X)) =
      toKan (A := ObjectClass.split J X) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun a b ↦ ?_
  change (completedSplitInclusion.map a b ≫ toKan.map _ _) ≫ 𝟙 _ = _
  simp only [completedSplitInclusion_map, Category.comp_id]
  rfl

/-- Restricting the full diagram along the literal split nerve recovers the given split diagram. -/
theorem toSpaces_restrict_split :
    splitNerveInclusion ≫ toSpaces (A := ObjectClass.all J X) =
      toSpaces (A := ObjectClass.split J X) := by
  ext n σ
  change EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1))))
    (KanIndex (ObjectClass.split J X)) at σ
  change (σ.comp SSet.{u} completedSplitInclusion).comp SSet.{u} toKan =
    σ.comp SSet.{u} (toKan (A := ObjectClass.split J X))
  rw [← toKan_restrict_split]
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun a b ↦ ?_
  change ((_ ≫ _) ≫ _) ≫ 𝟙 _ = _ ≫ _ ≫ _
  rw [Category.comp_id]
  exact Category.assoc _ _ _

variable (J X)

private abbrev Domain (n : SimplexCategoryᵒᵖ) :=
  SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1)))

private abbrev Bounded : SSet.{u + 1} := fullSubcategory (IndexNerve (ObjectClass.all J X))
  (IsCoded (ObjectClass.all J X))

private theorem splitSimplex_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((splitNerveInclusion (J := J) (X := X)).app n) := by
  intro F G h
  change EnrichedFunctor SSet.{u} (Domain n) (KanIndex (ObjectClass.split J X)) at F G
  change F.comp SSet.{u} completedSplitInclusion = G.comp SSet.{u} completedSplitInclusion at h
  have ho (x) : F.obj x = G.obj x := by
    apply ObjectProperty.FullSubcategory.ext
    exact congrArg (fun K => (K.obj x).obj) h
  rcases F with ⟨fo, fm, fid, fcomp⟩
  rcases G with ⟨go, gm, gid, gcomp⟩
  have hobj : fo = go := funext ho
  subst go
  refine EnrichedFunctor.ext SSet.{u} (fun _ => rfl) fun a b => ?_
  have map_heq (P Q : EnrichedFunctor SSet.{u} (Domain n) (KanIndex (ObjectClass.all J X)))
      (e : P = Q) : HEq (P.map a b) (Q.map a b) := by
    subst Q
    rfl
  have hm := map_heq _ _ h
  change HEq (fm a b ≫ completedSplitInclusion.map (fo a) (fo b))
    (gm a b ≫ completedSplitInclusion.map (fo a) (fo b)) at hm
  simp only [completedSplitInclusion_map] at hm
  rw [eqToHom_refl, Category.comp_id]
  exact (Category.comp_id (fm a b)).symm.trans
    ((eq_of_heq hm).trans (Category.comp_id (gm a b)))

private def splitObject (n : SimplexCategoryᵒᵖ) (F : (Bounded J X).obj n)
    (x : Domain.{u} n) : KanIndex (ObjectClass.split J X) :=
  ⟨(F.val.obj x).obj, by
  let v := SimplexCategory.const ⦋0⦌ n.unop x.as.down
  obtain ⟨i, hi⟩ := F.property v
  have h := congrArg (fun z => (simplicialNerveVertexEquiv _ z).obj) hi
  change (complete (decode (ObjectClass.all J X) i)).obj = (F.val.obj x).obj at h
  rw [← h]
  exact i.property⟩

private def splitSimplex (n : SimplexCategoryᵒᵖ) (F : (Bounded J X).obj n) :
    EnrichedFunctor SSet.{u} (Domain n) (KanIndex (ObjectClass.split J X)) :=
  { obj := splitObject J X n F
    map := F.val.map
    map_id := F.val.map_id
    map_comp := F.val.map_comp }

private theorem splitSimplex_image (n : SimplexCategoryᵒᵖ) (F : (Bounded J X).obj n) :
    (splitNerveInclusion.app n) (splitSimplex J X n F) = F.val := by
  change (splitSimplex J X n F).comp SSet.{u} completedSplitInclusion = F.val
  refine EnrichedFunctor.ext SSet.{u} (fun _ => rfl) fun a b => ?_
  change (F.val.map a b ≫ completedSplitInclusion.map (splitObject J X n F a)
    (splitObject J X n F b)) ≫ 𝟙 _ = F.val.map a b
  rw [completedSplitInclusion_map, Category.comp_id]
  exact Category.comp_id (F.val.map a b)

/-- The actual bounded full subcomplex factors through the literal split nerve. -/
def boundedToSplit :
    (fullSubcategory (IndexNerve (ObjectClass.all J X)) (IsCoded (ObjectClass.all J X)) :
      SSet.{u + 1}) ⟶ IndexNerve (ObjectClass.split J X) where
  app n := TypeCat.ofHom (splitSimplex J X n)
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro σ
    apply splitSimplex_injective J X b
    change splitNerveInclusion.app b (splitSimplex J X b ((Bounded J X).map f σ)) =
      splitNerveInclusion.app b ((SimplicialNerve (KanIndex (ObjectClass.split J X))).map f
        (splitSimplex J X a σ))
    rw [splitSimplex_image]
    have h := (splitNerveInclusion (J := J) (X := X)).naturality_apply f (splitSimplex J X a σ)
    rw [splitSimplex_image] at h
    exact h.symm

theorem boundedToSplit_comp :
    boundedToSplit J X ≫ splitNerveInclusion = boundedInclusion (ObjectClass.all J X) := by
  ext n σ
  exact splitSimplex_image J X n σ

/-- The bounded restriction with its source presented in the original site universe. -/
def smallToSplit : (SSet.uliftFunctor.{u + 1, u}).obj (SmallBoundedIndex (ObjectClass.all J X)) ⟶
    SimplicialNerve (KanIndex (ObjectClass.split J X)) :=
  (smallIndexIso (ObjectClass.all J X)).hom ≫ boundedToSplit J X

theorem smallToSplit_comp :
    smallToSplit J X ≫ splitNerveInclusion = smallInclusion (ObjectClass.all J X) := by
  rw [smallToSplit, Category.assoc, boundedToSplit_comp]

/-- Both diagrams restrict to exactly the same diagram on the actual small bounded nerve. -/
theorem toSpaces_restrict_small :
    smallInclusion (ObjectClass.all J X) ≫ toSpaces (A := ObjectClass.all J X) =
      smallToSplit J X ≫ toSpaces (A := ObjectClass.split J X) := by
  rw [← smallToSplit_comp, Category.assoc, toSpaces_restrict_split]

end

end HigherToposTheory.DerivedHypercoverColimit
