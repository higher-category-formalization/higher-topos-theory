module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
public import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Weighted realization as a coend

[HTT Remark 2.2.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=93)
(April 9, 2017, p. 75) presents realization with a cosimplicial weight as a
coend of copowers. Its summands give the pointwise left Kan extension along
the standard simplices. The right adjoint has the maps out of the weight
as its simplices.
-/

public section

open CategoryTheory Limits Opposite

universe u v

namespace HigherToposTheory.WeightedRealization

noncomputable section

variable {C : Type v} [Category.{u} C] (A : SimplexCategory ⥤ C)

section Copowers

variable [HasCoproducts.{u} C]

/-- The copower of the weight in each degree by a type. -/
@[expose, implicit_reducible]
def copowers : Type u ⥤ SimplexCategory ⥤ C :=
  (A ⋙ sigmaConst).flip

/-- The bifunctor with value `∐ (_ : Sₘ), Aⁿ` at `(op m, n)`. -/
abbrev bifunctor (S : SSet.{u}) : SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ C :=
  S ⋙ copowers A

/-- The inclusion of one summand of the copower at `(op m, n)`. -/
@[expose]
def summand (S : SSet.{u}) {m n : SimplexCategory} (x : S.obj (op m)) :
    A.obj n ⟶ ((bifunctor A S).obj (op m)).obj n :=
  Sigma.ι (fun _ : S.obj (op m) ↦ A.obj n) x

@[reassoc (attr := simp)]
theorem summand_reindex (S : SSet.{u}) {m m' n : SimplexCategory}
    (f : m ⟶ m') (x : S.obj (op m')) :
    summand A S (n := n) x ≫ ((bifunctor A S).map f.op).app n =
      summand A S (S.map f.op x) := by
  simp [summand, bifunctor, copowers, sigmaConst]

@[reassoc (attr := simp)]
theorem summand_weight (S : SSet.{u}) {m n n' : SimplexCategory}
    (f : n ⟶ n') (x : S.obj (op m)) :
    summand A S x ≫ ((bifunctor A S).obj (op m)).map f =
      A.map f ≫ summand A S x := by
  simp [summand, bifunctor, copowers, sigmaConst]

end Copowers

variable [HasCoproducts.{u} C] [HasCoequalizers C]

instance (S : SSet.{u}) : HasCoend (bifunctor A S) := by
  have : HasCoproducts.{0} C := has_smallest_coproducts_of_hasCoproducts
  have : HasColimitsOfSize.{0, 0} C := has_colimits_of_hasCoequalizers_and_coproducts
  infer_instance

/-- Weighted realization using the coend, with maps induced by reindexing
the copower summands along a simplicial map. -/
@[expose, implicit_reducible]
def realization : SSet.{u} ⥤ C where
  obj S := coend (bifunctor A S)
  map f := coend.map (Functor.whiskerRight f (copowers A))
  map_id S := by rw [Functor.whiskerRight_id', coend.map_id]
  map_comp f g := by rw [Functor.whiskerRight_comp, coend.map_comp]

/-- The generator corresponding to a simplex of the simplicial set. -/
@[expose]
def ι (S : SSet.{u}) {n : SimplexCategory} (x : S.obj (op n)) :
    A.obj n ⟶ (realization A).obj S :=
  summand A S x ≫ coend.ι (bifunctor A S) n

@[reassoc (attr := simp)]
theorem relation (S : SSet.{u}) {m n : SimplexCategory} (f : m ⟶ n)
    (x : S.obj (op n)) :
    A.map f ≫ ι A S x = ι A S (S.map f.op x) := by
  simpa [ι] using
    (summand A S (n := m) x) ≫= (coend.condition (bifunctor A S) f).symm

@[reassoc (attr := simp)]
theorem ι_map {S T : SSet.{u}} (f : S ⟶ T) {n : SimplexCategory}
    (x : S.obj (op n)) :
    ι A S x ≫ (realization A).map f = ι A T (f.app (op n) x) := by
  simp only [ι, Category.assoc, realization, coend.ι_map]
  change summand A S x ≫ ((copowers A).map (f.app (op n))).app n ≫ _ = _
  simp [summand, copowers, sigmaConst, ← Category.assoc]

/-- Morphisms out of the realization are determined on each simplex. -/
theorem hom_ext {S : SSet.{u}} {X : C} {f g : (realization A).obj S ⟶ X}
    (h : ∀ (n : SimplexCategory) (x : S.obj (op n)), ι A S x ≫ f = ι A S x ≫ g) :
    f = g := by
  apply coend.hom_ext
  intro n
  apply Sigma.hom_ext
  intro x
  change summand A S x ≫ coend.ι (bifunctor A S) n ≫ f =
    summand A S x ≫ coend.ι (bifunctor A S) n ≫ g
  rw [← Category.assoc, ← Category.assoc]
  exact h n x

/-- Descend a family of maps from the weight that respects the simplex relations. -/
def desc {S : SSet.{u}} {X : C} (k : ∀ (n : SimplexCategory), S.obj (op n) → (A.obj n ⟶ X))
    (hk : ∀ {m n : SimplexCategory} (f : m ⟶ n) (x : S.obj (op n)),
      A.map f ≫ k n x = k m (S.map f.op x)) :
    (realization A).obj S ⟶ X :=
  coend.desc (fun n ↦ Sigma.desc (k n)) (fun m n f ↦ by
    apply Sigma.hom_ext
    intro x
    calc
      _ = summand A S (S.map f.op x) ≫ Sigma.desc (k m) :=
        summand_reindex_assoc A S f x _
      _ = A.map f ≫ summand A S x ≫ Sigma.desc (k n) := by
        simpa only [summand, Sigma.ι_comp_desc] using (hk f x).symm
      _ = _ := (summand_weight_assoc A S f x _).symm)

@[reassoc (attr := simp)]
theorem ι_desc {S : SSet.{u}} {X : C} (k : ∀ (n : SimplexCategory),
    S.obj (op n) → (A.obj n ⟶ X))
    (hk : ∀ {m n : SimplexCategory} (f : m ⟶ n) (x : S.obj (op n)),
      A.map f ≫ k n x = k m (S.map f.op x)) (n : SimplexCategory) (x : S.obj (op n)) :
    ι A S x ≫ desc A k hk = k n x := by
  simp [ι, desc, summand, Category.assoc]

/-- The left extension unit selects the identity simplex in each standard simplex. -/
def unit : A ⟶ SSet.stdSimplex.{u} ⋙ realization A where
  app n := ι A (SSet.stdSimplex.obj n) (SSet.yonedaEquiv (𝟙 _))
  naturality m n f := by
    simp only [Functor.comp_obj, Functor.comp_map, relation, ι_map]
    rw [SSet.yonedaEquiv_naturality, Category.comp_id, ← SSet.yonedaEquiv_comp, Category.id_comp]

@[reassoc]
theorem unit_map {S : SSet.{u}} {n : SimplexCategory} (g : SSet.stdSimplex.obj n ⟶ S) :
    (unit A).app n ≫ (realization A).map g = ι A S (SSet.yonedaEquiv g) := by
  rw [unit, ι_map, ← SSet.yonedaEquiv_comp, Category.id_comp]

/-- The coend with its identity-simplex unit is the pointwise left Kan extension. -/
def isPointwiseLeftKanExtension :
    (Functor.LeftExtension.mk _ (unit A)).IsPointwiseLeftKanExtension := fun S ↦ by
  let k (c : Cocone (CostructuredArrow.proj SSet.stdSimplex S ⋙ A))
      (n : SimplexCategory) (x : S.obj (op n)) :=
    c.ι.app (CostructuredArrow.mk (SSet.yonedaEquiv.symm x))
  have hk (c : Cocone (CostructuredArrow.proj SSet.stdSimplex S ⋙ A))
      {m n : SimplexCategory} (f : m ⟶ n) (x : S.obj (op n)) :
      A.map f ≫ k c n x = k c m (S.map f.op x) := by
    let g : CostructuredArrow.mk (SSet.yonedaEquiv.symm (S.map f.op x)) ⟶
        CostructuredArrow.mk (SSet.yonedaEquiv.symm x) :=
      CostructuredArrow.homMk f (SSet.yonedaEquiv_symm_naturality_left f x)
    exact c.w g
  refine {
    desc := fun c ↦ desc A (k c) (hk c)
    fac := fun c j ↦ ?_
    uniq := fun c h hh ↦ ?_ }
  · obtain ⟨n, g, rfl⟩ := CostructuredArrow.mk_surjective j
    obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective g
    change ((unit A).app n ≫ (realization A).map (SSet.yonedaEquiv.symm x)) ≫ _ = _
    rw [unit_map, Equiv.apply_symm_apply, ι_desc]
  · apply hom_ext A
    intro n x
    have eq := hh (CostructuredArrow.mk (SSet.yonedaEquiv.symm x))
    change ((unit A).app n ≫ (realization A).map (SSet.yonedaEquiv.symm x)) ≫ h = k c n x at eq
    simpa [unit_map] using eq

instance : (realization A).IsLeftKanExtension (unit A) :=
  (isPointwiseLeftKanExtension A).isLeftKanExtension

/-- The canonical comparison with the chosen left Kan extension. -/
def isoKan [SSet.stdSimplex.{u}.HasPointwiseLeftKanExtension A] :
    realization A ≅ SSet.stdSimplex.{u}.leftKanExtension A :=
  (realization A).leftKanExtensionUnique (unit A) _
    (SSet.stdSimplex.{u}.leftKanExtensionUnit A)

@[reassoc]
theorem ι_isoKan_hom [SSet.stdSimplex.{u}.HasPointwiseLeftKanExtension A]
    (S : SSet.{u}) {n : SimplexCategory} (x : S.obj (op n)) :
    ι A S x ≫ (isoKan A).hom.app S =
      (SSet.stdSimplex.{u}.leftKanExtensionUnit A).app n ≫
        (SSet.stdSimplex.{u}.leftKanExtension A).map (SSet.yonedaEquiv.symm x) := by
  have compat : (unit A).app n ≫ (isoKan A).hom.app (SSet.stdSimplex.obj n) =
      (SSet.stdSimplex.{u}.leftKanExtensionUnit A).app n := by
    simp [isoKan, Functor.leftKanExtensionUnique, Functor.leftKanExtensionUniqueOfIso]
  rw [← SSet.yonedaEquiv.apply_symm_apply x, ← unit_map, Category.assoc,
    (isoKan A).hom.naturality, ← Category.assoc, compat]
  simp

section Singular

omit [HasCoproducts C] [HasCoequalizers C]

/-- The singular simplicial set of the weight, given by restricted Yoneda. -/
@[expose]
def singular : C ⥤ SSet.{u} := Presheaf.restrictedULiftYoneda.{0} A

/-- Degreewise singular simplices are maps from the corresponding weight. -/
@[expose]
def singularEquiv (X : C) (n : SimplexCategory) :
    ((singular A).obj X).obj (op n) ≃ (A.obj n ⟶ X) :=
  Equiv.ulift

theorem singularEquiv_map (X : C) {m n : SimplexCategory} (f : m ⟶ n)
    (x : ((singular A).obj X).obj (op n)) :
    singularEquiv A X m (((singular A).obj X).map f.op x) =
      A.map f ≫ singularEquiv A X n x := rfl

end Singular

/-- The coend realization is left adjoint to the singular functor. -/
def adjunction : realization A ⊣ singular A :=
  have : (uliftYoneda.{u} : SimplexCategory ⥤ SSet.{u}).HasPointwiseLeftKanExtension A :=
    (isPointwiseLeftKanExtension A).hasPointwiseLeftKanExtension
  let α : A ⟶ uliftYoneda.{u} ⋙ realization A := unit A
  have : (realization A).IsLeftKanExtension α :=
    inferInstanceAs ((realization A).IsLeftKanExtension (unit A))
  Presheaf.restrictedULiftYonedaAdjunction.{0} α

theorem homEquiv_apply {S : SSet.{u}} {X : C} (f : (realization A).obj S ⟶ X)
    (n : SimplexCategory) (x : S.obj (op n)) :
    singularEquiv A X n (((adjunction A).homEquiv S X f).app (op n) x) =
      ι A S x ≫ f := by
  have : (uliftYoneda.{u} : SimplexCategory ⥤ SSet.{u}).HasPointwiseLeftKanExtension A :=
    (isPointwiseLeftKanExtension A).hasPointwiseLeftKanExtension
  let α : A ⟶ uliftYoneda.{u} ⋙ realization A := unit A
  have : (realization A).IsLeftKanExtension α :=
    inferInstanceAs ((realization A).IsLeftKanExtension (unit A))
  have h := congrArg ULift.down
    (Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{0} α f x)
  change singularEquiv A X n (((adjunction A).homEquiv S X f).app (op n) x) =
    (unit A).app n ≫ (realization A).map (SSet.yonedaEquiv.symm x) ≫ f at h
  rwa [unit_map_assoc, Equiv.apply_symm_apply] at h

end

end HigherToposTheory.WeightedRealization
