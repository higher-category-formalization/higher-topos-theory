module

public import HigherToposTheory.Chapter1.SimplicialOvercategories
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Join.Basic
import LeanFormalizations.Quasicategories.JoinWithTerminal
import Mathlib.CategoryTheory.WithTerminal.Cone

/-!
# The universal property and nerve of an ordinary slice

The opening paragraph on p. 42 of HTT identifies diagrams in the ordinary
slice with functors on the join with a point having fixed right restriction.

In HTT Remark 1.2.9.6, a simplex of the overcategory over a vertex
of an ordinary nerve is a chain terminating at the chosen object.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod

universe v u

namespace HigherToposTheory

noncomputable section

private instance (n : ℕ) : Quiver.IsThin (WithTerminal (Fin (n + 1))) :=
  fun
  | WithTerminal.of i, WithTerminal.of j => inferInstanceAs (Subsingleton (i ⟶ j))
  | WithTerminal.star, WithTerminal.of _ => inferInstanceAs (Subsingleton PEmpty)
  | i, WithTerminal.star => inferInstanceAs (Subsingleton (i ⟶ WithTerminal.star))

private def splitLast (n : ℕ) : Fin (n + 2) ⥤ WithTerminal (Fin (n + 1)) where
  obj := Fin.lastCases WithTerminal.star WithTerminal.of
  map {i j} f := by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact 𝟙 _
    · exact ((not_le_of_gt (Fin.castSucc_lt_last _)) (leOfHom f)).elim
    · rw [Fin.lastCases_castSucc, Fin.lastCases_last]
      exact WithTerminal.homFrom _
    · rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact homOfLE (Fin.castSucc_le_castSucc_iff.mp (leOfHom f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def appendLast (n : ℕ) : WithTerminal (Fin (n + 1)) ⥤ Fin (n + 2) :=
  WithTerminal.lift (Z := Fin.last (n + 1)) (Fin.castSuccFunctor (n + 1))
    (fun i ↦ homOfLE (Fin.le_last i.castSucc)) (by intros; apply Subsingleton.elim)

private theorem splitLast_appendLast (n : ℕ) : splitLast n ⋙ appendLast n = 𝟭 _ := by
  have h (i) : (splitLast n ⋙ appendLast n).obj i = i := by
    induction i using Fin.lastCases <;> simp [splitLast, appendLast]
  exact CategoryTheory.Functor.ext_of_iso
    (NatIso.ofComponents (fun i ↦ eqToIso (h i)) (by intros; apply Subsingleton.elim)) h

private theorem appendLast_splitLast (n : ℕ) : appendLast n ⋙ splitLast n = 𝟭 _ := by
  have h (i) : (appendLast n ⋙ splitLast n).obj i = i := by
    cases i <;> simp [splitLast, appendLast]
  exact CategoryTheory.Functor.ext_of_iso
    (NatIso.ofComponents (fun i ↦ eqToIso (h i)) (by intros; apply Subsingleton.elim)) h

private def endingArrowsEquiv (C : Type u) [Category.{v} C] (X : C) (n : ℕ) :
    { F : ComposableArrows C (n + 1) // F.right = X } ≃
      { F : WithTerminal (Fin (n + 1)) ⥤ C // F.obj WithTerminal.star = X } where
  toFun F := ⟨appendLast n ⋙ F.val, F.property⟩
  invFun F := ⟨splitLast n ⋙ F.val, by
    change F.val.obj (Fin.lastCases WithTerminal.star WithTerminal.of (Fin.last (n + 1))) = X
    rw [Fin.lastCases_last]
    exact F.property⟩
  left_inv F := by
    apply Subtype.ext
    exact congrArg (fun P : Fin (n + 2) ⥤ Fin (n + 2) ↦ P ⋙ F.val)
      (splitLast_appendLast n)
  right_inv F := by
    apply Subtype.ext
    exact congrArg (fun P : WithTerminal (Fin (n + 1)) ⥤ WithTerminal (Fin (n + 1)) ↦ P ⋙ F.val)
      (appendLast_splitLast n)

private def sliceFromTerminating {J C : Type*} [Category* J] [Category* C] {X : C}
    (F : WithTerminal J ⥤ C) (h : F.obj WithTerminal.star = X) : J ⥤ Over X :=
  Over.lift (WithTerminal.incl ⋙ F)
    { app i := F.map (WithTerminal.homFrom i) ≫ eqToHom h
      naturality := by
        intro i j f
        change F.map (WithTerminal.incl.map f) ≫
          (F.map (WithTerminal.homFrom j) ≫ eqToHom h) =
            (F.map (WithTerminal.homFrom i) ≫ eqToHom h) ≫ 𝟙 X
        rw [Category.comp_id, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
        exact congrArg (fun m ↦ F.map m ≫ eqToHom h) (Subsingleton.elim _ _) }

private def terminatingSliceEquiv {J C : Type*} [Category* J] [Category* C] (X : C) :
    { F : WithTerminal J ⥤ C // F.obj WithTerminal.star = X } ≃ (J ⥤ Over X) where
  toFun F := sliceFromTerminating F.val F.property
  invFun G := ⟨WithTerminal.liftFromOver.obj G, rfl⟩
  left_inv F := by
    obtain ⟨F, h⟩ := F
    subst X
    apply Subtype.ext
    change WithTerminal.liftFromOver.obj (sliceFromTerminating F rfl) = F
    have hObj (i : WithTerminal J) :
        (WithTerminal.liftFromOver.obj (sliceFromTerminating F rfl)).obj i = F.obj i := by
      cases i <;> rfl
    refine CategoryTheory.Functor.ext_of_iso (NatIso.ofComponents (fun i ↦ eqToIso (hObj i)) ?_) hObj
    intro i j f
    cases i with
    | of i =>
      cases j with
      | of j =>
        change F.map f ≫ 𝟙 _ = 𝟙 _ ≫ F.map f
        rw [Category.comp_id, Category.id_comp]
      | star =>
        change (F.map (WithTerminal.homFrom i) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ F.map f
        rw [Category.comp_id, Category.comp_id, Category.id_comp]
        exact congrArg F.map (Subsingleton.elim _ _)
    | star =>
      cases j with
      | of j => exact (WithTerminal.false_of_from_star f).elim
      | star =>
        change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ F.map f
        rw [show f = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
  right_inv G := by
    change sliceFromTerminating (WithTerminal.liftFromOver.obj G) rfl = G
    let H := sliceFromTerminating (WithTerminal.liftFromOver.obj G) rfl
    have hObj (i : J) : H.obj i = G.obj i := by
      change Over.mk ((G.obj i).hom ≫ 𝟙 X) = G.obj i
      rw [Category.comp_id]
      obtain ⟨Y, f, hf⟩ := Over.mk_surjective (G.obj i)
      rw [← hf]
      rfl
    refine CategoryTheory.Functor.ext_of_iso (NatIso.ofComponents (fun i ↦ eqToIso (hObj i)) ?_) hObj
    intro i j f
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, eqToIso.hom, Over.eqToHom_left]
    change (G.map f).left ≫ 𝟙 _ = 𝟙 _ ≫ (G.map f).left
    rw [Category.comp_id, Category.id_comp]

private theorem joinPointMap_castSucc {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom i.castSucc =
      (f.toOrderHom i).castSucc := by
  have h := congrArg WithInitial.down (AugmentedSimplexCategory.inl_comp_tensorHom
    (AugmentedSimplexCategory.inclusion.map f) (𝟙 (WithInitial.of ⦋0⦌)))
  change AugmentedSimplexCategory.inl' ⦋m⦌ ⦋0⦌ ≫
      AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌) =
      f ≫ AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌ at h
  exact congrArg (fun a ↦ SimplexCategory.Hom.toOrderHom a i) h

private theorem joinPointMap_last {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)).toOrderHom (Fin.last (m + 1)) =
      Fin.last (n + 1) := by
  have h := congrArg WithInitial.down (AugmentedSimplexCategory.inr_comp_tensorHom
    (AugmentedSimplexCategory.inclusion.map f) (𝟙 (WithInitial.of ⦋0⦌)))
  change AugmentedSimplexCategory.inr' ⦋m⦌ ⦋0⦌ ≫
      AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌) =
      𝟙 _ ≫ AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌ at h
  rw [Category.id_comp] at h
  exact congrArg (fun a ↦ SimplexCategory.Hom.toOrderHom a 0) h

/-- The map from the standard point classifying an object in the ordinary nerve. -/
abbrev nervePoint {C : Type u} [Category.{v} C] (X : C) :
    Δ[0] ⟶ nerve C :=
  SSet.yonedaEquiv.symm (nerveEquiv.symm X)

private def joinedArrowsEquiv (C : Type u) [Category.{v} C] (n : ℕ) :
    (simplicialJoin (Δ[n] : SSet.{max u v}) Δ[0] ⟶ nerve C) ≃
      ComposableArrows C (n + 1) :=
  ((simplicialJoinStdIso n 0).homCongr (Iso.refl _)).trans SSet.yonedaEquiv

private theorem joinedArrowsEquiv_restriction {C : Type u} [Category.{v} C] (X : C) (n : ℕ)
    (f : simplicialJoin (Δ[n] : SSet.{max u v}) Δ[0] ⟶ nerve C) :
    simplicialJoinInr (Δ[n] : SSet.{max u v}) Δ[0] ≫ f = nervePoint X ↔
      (joinedArrowsEquiv C n f).right = X := by
  let i := simplicialJoinStdIso.{max u v} n 0
  have h : simplicialJoinInr (Δ[n] : SSet.{max u v}) Δ[0] ≫ f =
      SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌) ≫ i.inv ≫ f := by
    rw [← simplicialJoinStdIso_inr, Category.assoc]
    change _ = simplicialJoinInr _ _ ≫ i.hom ≫ i.inv ≫ f
    rw [i.hom_inv_id_assoc]
  rw [h, ← SSet.yonedaEquiv.injective.eq_iff, ← SSet.yonedaEquiv_naturality]
  let e := SSet.yonedaEquiv (X := nerve C) (n := ⦋0⦌)
  let vertex : (nerve C).obj (op ⦋0⦌) := nerveEquiv.symm X
  change _ = e (e.symm vertex) ↔ _
  rw [e.apply_symm_apply]
  let atZero : (nerve C).obj (op ⦋0⦌) ≃ C := nerveEquiv
  change _ = atZero.symm X ↔ _
  rw [← atZero.injective.eq_iff, atZero.apply_symm_apply]
  simp only [joinedArrowsEquiv]
  rfl

private def nerveSliceSimplexEquiv {C : Type u} [Category.{v} C] (X : C) (n : ℕ) :
    (simplicialOvercategoryAtSimplex (S := nerve C) (n := ⦋0⦌) (nerveEquiv.symm X)).obj (op ⦋n⦌) ≃
      ComposableArrows (Over X) n :=
  (simplicialOvercategorySimplexEquiv (nervePoint X) ⦋n⦌).trans
    (((joinedArrowsEquiv C n).subtypeEquiv (joinedArrowsEquiv_restriction X n)).trans
      ((endingArrowsEquiv C X n).trans (terminatingSliceEquiv X)))

private abbrev joinPointMap {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :=
  AugmentedSimplexCategory.tensorHomOf f (𝟙 ⦋0⦌)

private abbrev simplexFunctor {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) : Fin (m + 1) ⥤ Fin (n + 1) :=
  (SimplexCategory.toCat.map f).toFunctor

private theorem joinedArrowsEquiv_naturality {C : Type u} [Category.{v} C] {m n : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (g : simplicialJoin (Δ[n] : SSet.{max u v}) Δ[0] ⟶ nerve C) :
    joinedArrowsEquiv C m (simplicialJoinBifunctor.map (SSet.stdSimplex.map f ×ₘ 𝟙 Δ[0]) ≫ g) =
      (nerve C).map (joinPointMap f).op (joinedArrowsEquiv C n g) := by
  let i := simplicialJoinStdIso.{max u v} m 0
  let j := simplicialJoinStdIso.{max u v} n 0
  have he :
      simplicialJoinBifunctor.map (SSet.stdSimplex.map f ×ₘ 𝟙 Δ[0]) ≫ j.hom =
        i.hom ≫ SSet.stdSimplex.map (joinPointMap f) := by
    simpa only [CategoryTheory.Functor.map_id] using
      simplicialJoinStdIso_naturality.{max u v} f (𝟙 ⦋0⦌)
  have h := congrArg (fun k ↦ i.inv ≫ k ≫ j.inv) he
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at h
  change SSet.yonedaEquiv (i.inv ≫
      (simplicialJoinBifunctor.map (SSet.stdSimplex.map f ×ₘ 𝟙 Δ[0]) ≫ g) ≫ 𝟙 _) =
    (nerve C).map (joinPointMap f).op (SSet.yonedaEquiv (j.inv ≫ g ≫ 𝟙 _))
  rw [Category.comp_id, Category.comp_id, SSet.yonedaEquiv_naturality, ← Category.assoc, h,
    Category.assoc]

private theorem appendLast_naturality {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    appendLast m ⋙ simplexFunctor (joinPointMap f) =
      WithTerminal.map (simplexFunctor f) ⋙ appendLast n := by
  have h (i : WithTerminal (Fin (m + 1))) :
      (appendLast m ⋙ simplexFunctor (joinPointMap f)).obj i =
        (WithTerminal.map (simplexFunctor f) ⋙ appendLast n).obj i := by
    cases i with
    | star => exact joinPointMap_last f
    | of i => exact joinPointMap_castSucc f i
  exact CategoryTheory.Functor.ext_of_iso
    (NatIso.ofComponents (fun i ↦ eqToIso (h i)) (by intros; apply Subsingleton.elim)) h

private theorem sliceFromTerminating_naturality {I J C : Type*} [Category* I] [Category* J]
    [Category* C] {X : C} (f : I ⥤ J) (F : WithTerminal J ⥤ C) (h : F.obj WithTerminal.star = X) :
    sliceFromTerminating (WithTerminal.map f ⋙ F) h = f ⋙ sliceFromTerminating F h :=
  rfl

section Ordinary

open scoped CategoryTheory.Join
open LeanFormalizations.Quasicategories.JoinWithTerminal

variable {I J C : Type*} [Category* I] [Category* J] [Category* C]

private def fixedRightAt (J : Type*) [Category* J] (x : Fin 1 ⥤ C) :
    FixedRight J (x.obj 0) (Fin 1) ≃
      { F : J ⋆ Fin 1 ⥤ C // Join.inclRight J (Fin 1) ⋙ F = x } where
  toFun F := ⟨F.val, F.property.trans (nerveEquiv.symm_apply_apply x)⟩
  invFun F := ⟨F.val, F.property.trans (nerveEquiv.symm_apply_apply x).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The ordinary universal property at the start of HTT §1.2.9 (p. 42).
The category [0] is `Fin 1`. The right restriction equals the entire functor `x`. -/
def ordinaryOvercategoryHomEquiv (J : Type*) [Category* J] (x : Fin 1 ⥤ C) :
    (J ⥤ Over (x.obj 0)) ≃
      { F : J ⋆ Fin 1 ⥤ C // Join.inclRight J (Fin 1) ⋙ F = x } :=
  (terminatingSliceEquiv (x.obj 0)).symm.trans
    ((fixedEquiv J (0 : Fin 1) (x.obj 0)).trans (fixedRightAt J x))

/-- The object formulation, with the unique functor from [0] at `X`. -/
def ordinaryOvercategoryAtHomEquiv (J : Type*) [Category* J] (X : C) :
    (J ⥤ Over X) ≃
      { F : J ⋆ Fin 1 ⥤ C //
        Join.inclRight J (Fin 1) ⋙ F = (Functor.const (Fin 1)).obj X } :=
  ordinaryOvercategoryHomEquiv J ((Functor.const (Fin 1)).obj X)

variable (x : Fin 1 ⥤ C)

/-- The left block is the underlying diagram in C. -/
theorem ordinaryOvercategoryHomEquiv_inclLeft (F : J ⥤ Over (x.obj 0)) :
    Join.inclLeft J (Fin 1) ⋙ (ordinaryOvercategoryHomEquiv J x F).val =
      F ⋙ Over.forget (x.obj 0) := by
  rfl

/-- Each mixed edge is the corresponding structure arrow over the chosen object,
with endpoints identified by the two restrictions. -/
theorem ordinaryOvercategoryHomEquiv_edge (F : J ⥤ Over (x.obj 0)) (j : J) :
    (ordinaryOvercategoryHomEquiv J x F).val.map (Join.edge j (0 : Fin 1)) ≫
        eqToHom (CategoryTheory.Functor.congr_obj (ordinaryOvercategoryHomEquiv J x F).property 0) =
      eqToHom (CategoryTheory.Functor.congr_obj (ordinaryOvercategoryHomEquiv_inclLeft x F) j) ≫
        (F.obj j).hom := by
  change (F.obj j).hom ≫ 𝟙 _ = 𝟙 _ ≫ (F.obj j).hom
  rw [Category.comp_id, Category.id_comp]

/-- Restricting the joined diagram amounts to restricting the corresponding
diagram of arrows into the base object. -/
theorem ordinaryOvercategoryHomEquiv_symm_naturality (f : I ⥤ J)
    (G : { F : J ⋆ Fin 1 ⥤ C // Join.inclRight J (Fin 1) ⋙ F = x }) :
    (ordinaryOvercategoryHomEquiv I x).symm
        ⟨Join.mapPair f (𝟭 (Fin 1)) ⋙ G.val, G.property⟩ =
      f ⋙ (ordinaryOvercategoryHomEquiv J x).symm G := by
  let H := (fixedRightAt J x).symm G
  have e :
      (fixedEquiv I (0 : Fin 1) (x.obj 0)).symm
          ⟨Join.mapPair f (𝟭 (Fin 1)) ⋙ H.val, H.property⟩ =
        ⟨WithTerminal.map f ⋙ ((fixedEquiv J (0 : Fin 1) (x.obj 0)).symm H).val,
          ((fixedEquiv J (0 : Fin 1) (x.obj 0)).symm H).property⟩ :=
    Subtype.ext (fixedEquiv_symm_naturality (0 : Fin 1) f H)
  exact (congrArg (terminatingSliceEquiv (x.obj 0)) e).trans
    (sliceFromTerminating_naturality f _ _)

/-- Strict naturality in every test category. -/
theorem ordinaryOvercategoryHomEquiv_naturality (f : I ⥤ J) (F : J ⥤ Over (x.obj 0)) :
    (ordinaryOvercategoryHomEquiv I x (f ⋙ F)).val =
      Join.mapPair f (𝟭 (Fin 1)) ⋙ (ordinaryOvercategoryHomEquiv J x F).val := by
  have e := ordinaryOvercategoryHomEquiv_symm_naturality x f (ordinaryOvercategoryHomEquiv J x F)
  rw [Equiv.symm_apply_apply] at e
  exact congrArg Subtype.val ((ordinaryOvercategoryHomEquiv I x).eq_symm_apply.mp e.symm)

end Ordinary

private theorem nerveSliceSimplexEquiv_naturality {C : Type u} [Category.{v} C] (X : C)
    {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (x : (simplicialOvercategoryAtSimplex (S := nerve C) (n := ⦋0⦌)
      (nerveEquiv.symm X)).obj (op ⦋n⦌)) :
    nerveSliceSimplexEquiv X m
        ((simplicialOvercategoryAtSimplex (S := nerve C) (n := ⦋0⦌) (nerveEquiv.symm X)).map f.op x) =
      (nerve (Over X)).map f.op (nerveSliceSimplexEquiv X n x) := by
  let p := nervePoint X
  let y := (simplicialOvercategory p).map f.op x
  let a := (simplicialOvercategorySimplexEquiv p ⦋m⦌ y).val
  let b := (simplicialOvercategorySimplexEquiv p ⦋n⦌ x).val
  have hab : joinedArrowsEquiv C m a =
      simplexFunctor (joinPointMap f) ⋙ joinedArrowsEquiv C n b := by
    change joinedArrowsEquiv C m (simplicialOvercategorySimplexEquiv p ⦋m⦌ y).val = _
    rw [simplicialOvercategorySimplexEquiv_naturality p f x]
    exact joinedArrowsEquiv_naturality f b
  let g := simplexFunctor f
  let A := appendLast m ⋙ joinedArrowsEquiv C m a
  let B := appendLast n ⋙ joinedArrowsEquiv C n b
  have hA : A.obj WithTerminal.star = X :=
    (joinedArrowsEquiv_restriction X m a).mp (simplicialOvercategorySimplexEquiv p ⦋m⦌ y).property
  have hB : B.obj WithTerminal.star = X :=
    (joinedArrowsEquiv_restriction X n b).mp (simplicialOvercategorySimplexEquiv p ⦋n⦌ x).property
  have hAB : (⟨A, hA⟩ : {F : WithTerminal (Fin (m + 1)) ⥤ C // F.obj WithTerminal.star = X}) =
      ⟨WithTerminal.map g ⋙ B, hB⟩ := by
    apply Subtype.ext
    change appendLast m ⋙ joinedArrowsEquiv C m a = WithTerminal.map g ⋙ B
    rw [hab]
    exact congrArg (fun P : WithTerminal (Fin (m + 1)) ⥤ Fin (n + 2) ↦
      P ⋙ joinedArrowsEquiv C n b) (appendLast_naturality f)
  exact (congrArg (terminatingSliceEquiv X) hAB).trans (sliceFromTerminating_naturality g B hB)

/-- The overcategory of an ordinary nerve at `X` is the nerve of the ordinary slice over `X`. -/
def nerveOvercategoryIso (C : Type u) [Category.{v} C] (X : C) :
    simplicialOvercategoryAtSimplex (S := nerve C) (n := ⦋0⦌) (nerveEquiv.symm X) ≅
      nerve (Over X) :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso (nerveSliceSimplexEquiv X d.unop.len))
    (by
      rintro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ f
      apply ConcreteCategory.hom_ext
      intro x
      exact nerveSliceSimplexEquiv_naturality X f.unop x)

/-- Forgetting the maps to `X` keeps exactly the initial block of the joined chain. -/
theorem nerveOvercategoryIso_hom_app_forget {C : Type u} [Category.{v} C] (X : C) (n : ℕ)
    (x : (simplicialOvercategoryAtSimplex (S := nerve C) (n := ⦋0⦌)
      (nerveEquiv.symm X)).obj (op ⦋n⦌)) :
    (show ComposableArrows (Over X) n from (nerveOvercategoryIso C X).hom.app (op ⦋n⦌) x) ⋙
      Over.forget X =
      (show ComposableArrows C n from (nerve C).map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).op
        (SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫
          (simplicialOvercategorySimplexEquiv (nervePoint X) ⦋n⦌ x).val))) := by
  let a := (simplicialOvercategorySimplexEquiv (nervePoint X) ⦋n⦌ x).val
  change Fin.castSuccFunctor (n + 1) ⋙ joinedArrowsEquiv C n a =
    simplexFunctor (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) ⋙
      (show ComposableArrows C (n + 1) from SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ a))
  have h : joinedArrowsEquiv C n a = SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ a) := by
    change SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ a ≫ 𝟙 _) = _
    rw [Category.comp_id]
  rw [h]
  rfl

end

end HigherToposTheory
