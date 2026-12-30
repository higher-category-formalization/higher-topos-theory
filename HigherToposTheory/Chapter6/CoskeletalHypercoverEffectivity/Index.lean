module

public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic
import Mathlib.Order.Preorder.Finite

/-!
# Indexing square for the semisimplicial retract

In the proof of HTT Lemma 6.5.3.9 (April 2017, pp. 678–679), the first
coordinate of each indexing functor can be replaced by the empty simplex
in degrees below the truncation bound. The second coordinate retains the
original face maps throughout.
-/

public section

noncomputable section

open CategoryTheory
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

-- This is the underlying full subcategory of `SemiSimplexCoskeletal.SemiTruncated n`.
local notation:max "DegreeBound" n:max =>
  ObjectProperty.FullSubcategory (fun a : SemiSimplexCategory ↦ SemiSimplexCategory.len a ≤ n)

set_option backward.isDefEq.respectTransparency false

abbrev simplex : SemiSimplexCategory ⥤ SimplexCategory :=
  SemiSimplexCategory.toSimplexCategory

abbrev truncatedSimplex (n : ℕ) : DegreeBound n ⥤ SimplexCategory :=
  ObjectProperty.ι _ ⋙ simplex

/-- The ordinary index of the augmented bisimplicial Čech object. -/
abbrev CechIndex := AugmentedSimplexCategory × SimplexCategory

/-- The diagonal, with augmentation allowed in the first coordinate. -/
def diagonal : SimplexCategory ⥤ CechIndex :=
  AugmentedSimplexCategory.inclusion.prod' (𝟭 _)

/-- The degree zero row of the augmented bisimplicial index. -/
def zeroRow : SimplexCategory ⥤ CechIndex :=
  ((Functor.const _).obj (WithInitial.of ⦋0⦌)).prod' (𝟭 _)

/-- The augmentation row of the augmented bisimplicial index. -/
def emptyRow : SimplexCategory ⥤ CechIndex :=
  ((Functor.const _).obj WithInitial.star).prod' (𝟭 _)

/-- On opposites, the empty row is right adjoint to the second projection.
This adjunction gives the cofinality of the augmentation row. -/
def emptyRowAdjunction : emptyRow ⊣ CategoryTheory.Prod.snd _ _ :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun f := f.2
          invFun g := (WithInitial.starInitial.to _, g)
          left_inv _ := Prod.hom_ext (WithInitial.starInitial.hom_ext _ _) rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := Prod.hom_ext (WithInitial.starInitial.hom_ext _ _) rfl
      homEquiv_naturality_right _ _ := rfl }

/-- The unique map from each simplex to `[0]` gives the diagonal-to-row map. -/
def diagonalToZeroRow : diagonal ⟶ zeroRow :=
  NatTrans.prod'
    { app x := AugmentedSimplexCategory.inclusion.map (SimplexCategory.const x ⦋0⦌ 0)
      naturality x y f := by
        change AugmentedSimplexCategory.inclusion.map f ≫
          AugmentedSimplexCategory.inclusion.map _ =
          AugmentedSimplexCategory.inclusion.map _ ≫ 𝟙 _
        rw [← Functor.map_comp, Category.comp_id]
        apply congrArg AugmentedSimplexCategory.inclusion.map
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext i
        exact @Subsingleton.elim (Fin 1) _ _ _ }
    (𝟙 _)

/-- The upper right functor `δˢ` in the indexing square, on the truncation. -/
abbrev truncatedDiagonal (n : ℕ) : DegreeBound n ⥤ CechIndex :=
  truncatedSimplex n ⋙ diagonal

/-- The lower right functor in the indexing square, on the truncation. -/
abbrev truncatedZeroRow (n : ℕ) : DegreeBound n ⥤ CechIndex :=
  truncatedSimplex n ⋙ zeroRow

private theorem len_le_of_hom {n : ℕ} {x y : DegreeBound n} (f : x ⟶ y) :
    x.obj.len ≤ y.obj.len :=
  SimplexCategory.len_le_of_mono (simplex.map f.hom)

private theorem eqToHom_fst {a b : CechIndex} (h : a = b) :
    (eqToHom h).1 = eqToHom (congrArg _root_.Prod.fst h) := by
  subst h
  rfl

private theorem eqToHom_snd {a b : CechIndex} (h : a = b) :
    (eqToHom h).2 = eqToHom (congrArg _root_.Prod.snd h) := by
  subst h
  rfl

private abbrev firstObj {n : ℕ} (F : DegreeBound n ⥤ SimplexCategory)
    (x : DegreeBound n) : AugmentedSimplexCategory :=
  if x.obj.len < n then .star else .of (F.obj x)

private theorem firstObj_lt {n : ℕ} (F : DegreeBound n ⥤ SimplexCategory)
    {x : DegreeBound n} (hx : x.obj.len < n) : firstObj F x = .star :=
  ite_eq_left hx

private theorem firstObj_top {n : ℕ} (F : DegreeBound n ⥤ SimplexCategory)
    {x : DegreeBound n} (hx : ¬ x.obj.len < n) :
    firstObj F x = AugmentedSimplexCategory.inclusion.obj (F.obj x) :=
  ite_eq_right hx

private def firstInitial {n : ℕ} (F : DegreeBound n ⥤ SimplexCategory)
    {x : DegreeBound n} (hx : x.obj.len < n) : Limits.IsInitial (firstObj F x) :=
  WithInitial.starInitial.ofIso (eqToIso (firstObj_lt F hx).symm)

private def firstMap {n : ℕ} (F : DegreeBound n ⥤ SimplexCategory)
    {x y : DegreeBound n} (f : x ⟶ y) : firstObj F x ⟶ firstObj F y :=
  if hx : x.obj.len < n then (firstInitial F hx).to _
  else
    let hy : ¬ y.obj.len < n := fun h ↦ hx ((len_le_of_hom f).trans_lt h)
    eqToHom (firstObj_top F hx) ≫ AugmentedSimplexCategory.inclusion.map (F.map f) ≫
      eqToHom (firstObj_top F hy).symm

private abbrev first {n : ℕ} (F : DegreeBound n ⥤ SimplexCategory) :
    DegreeBound n ⥤ AugmentedSimplexCategory where
  obj := firstObj F
  map := firstMap F
  map_id x := by
    by_cases hx : x.obj.len < n
    · exact (firstInitial F hx).hom_ext _ _
    · simp only [firstMap, dite_eq_right hx]
      rw [F.map_id, AugmentedSimplexCategory.inclusion.map_id, Category.id_comp, eqToHom_trans,
        eqToHom_refl]
  map_comp {x y z} f g := by
    by_cases hx : x.obj.len < n
    · exact (firstInitial F hx).hom_ext _ _
    · have hy : ¬ y.obj.len < n := fun h ↦ hx ((len_le_of_hom f).trans_lt h)
      simp only [firstMap, dite_eq_right hx, dite_eq_right hy, Functor.map_comp, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The modified diagonal in the printed proof. -/
def boundaryDiagonal (n : ℕ) : DegreeBound n ⥤ CechIndex :=
  (first (truncatedSimplex n)).prod' (truncatedSimplex n)

/-- The modified degree zero row in the printed proof. -/
def boundaryZeroRow (n : ℕ) : DegreeBound n ⥤ CechIndex :=
  (first ((Functor.const _).obj ⦋0⦌)).prod' (truncatedSimplex n)

private def firstToOriginal {n : ℕ} (F : DegreeBound n ⥤ SimplexCategory) :
    first F ⟶ F ⋙ AugmentedSimplexCategory.inclusion where
  app x :=
    if hx : x.obj.len < n then (firstInitial F hx).to _
    else eqToHom (firstObj_top F hx)
  naturality x y f := by
    by_cases hx : x.obj.len < n
    · exact (firstInitial F hx).hom_ext _ _
    · have hy : ¬ y.obj.len < n := fun h ↦ hx ((len_le_of_hom f).trans_lt h)
      simp only [first, firstMap, dite_eq_right hx, dite_eq_right hy, Functor.comp_map, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id]

private theorem endomorphism_eq_id {n : ℕ} {x : DegreeBound n}
    (f : x ⟶ x) : f = 𝟙 x := by
  apply ObjectProperty.hom_ext
  apply SemiSimplexCategory.hom_ext
  ext i
  exact congrArg Fin.val (congrFun (SemiSimplexCategory.homEquiv f.hom).strictMono.eq_id i)

private theorem eq_of_top {n : ℕ} {x y : DegreeBound n}
    (hx : ¬ x.obj.len < n) (hy : ¬ y.obj.len < n) : x = y := by
  apply ObjectProperty.FullSubcategory.ext
  apply SemiSimplexCategory.ext
  exact (le_antisymm x.property (Nat.le_of_not_gt hx)).trans
    (le_antisymm y.property (Nat.le_of_not_gt hy)).symm

private def boundaryFirstMap {n : ℕ} {F G : DegreeBound n ⥤ SimplexCategory}
    (α : ∀ x, F.obj x ⟶ G.obj x) : first F ⟶ first G where
  app x :=
    if hx : x.obj.len < n then (firstInitial F hx).to _
    else eqToHom (firstObj_top F hx) ≫ AugmentedSimplexCategory.inclusion.map (α x) ≫
      eqToHom (firstObj_top G hx).symm
  naturality x y f := by
    by_cases hx : x.obj.len < n
    · exact (firstInitial F hx).hom_ext _ _
    · have hy : ¬ y.obj.len < n := fun h ↦ hx ((len_le_of_hom f).trans_lt h)
      have hxy := eq_of_top hx hy
      subst y
      rw [endomorphism_eq_id f, (first F).map_id, (first G).map_id,
        Category.id_comp, Category.comp_id]

private def toZero (n : ℕ) (x : DegreeBound n) :
    (truncatedSimplex n).obj x ⟶ ⦋0⦌ :=
  SimplexCategory.const _ _ 0

/-- The top horizontal arrow of the ordinary indexing square. -/
def boundaryToDiagonal (n : ℕ) : boundaryDiagonal n ⟶ truncatedDiagonal n :=
  NatTrans.prod' (firstToOriginal _) (𝟙 _)

/-- The bottom horizontal arrow of the ordinary indexing square. -/
def boundaryToZeroRow (n : ℕ) : boundaryZeroRow n ⟶ truncatedZeroRow n :=
  NatTrans.prod' (firstToOriginal _) (𝟙 _)

/-- The augmentation edge of the degree-zero Čech row over a fixed simplex. -/
def zeroRowAugmentation (m : SimplexCategory) : emptyRow.obj m ⟶ zeroRow.obj m := by
  change ((WithInitial.star, m) : CechIndex) ⟶ (.of ⦋0⦌, m)
  exact (WithInitial.homTo ⦋0⦌, 𝟙 m)

/-- Below the truncation degree, the modified zero row is the augmentation row. -/
theorem boundaryZeroRow_obj_lt {n : ℕ} (x : DegreeBound n) (hx : x.obj.len < n) :
    (boundaryZeroRow n).obj x = (emptyRow.obj ((truncatedSimplex n).obj x)) :=
  Prod.ext (firstObj_lt _ hx) rfl

/-- The comparison below the bound uses exactly the augmentation edge
from the nonaugmented degree zero row. -/
theorem boundaryToZeroRow_app_lt {n : ℕ} (x : DegreeBound n) (hx : x.obj.len < n) :
    (boundaryToZeroRow n).app x = eqToHom (boundaryZeroRow_obj_lt x hx) ≫
      zeroRowAugmentation ((truncatedSimplex n).obj x) := by
  apply Prod.hom_ext
  · exact (firstInitial ((Functor.const (DegreeBound n)).obj ⦋0⦌) hx).hom_ext _ _
  · change 𝟙 _ = (eqToHom (boundaryZeroRow_obj_lt x hx)).2 ≫ 𝟙 _
    rw [eqToHom_snd, eqToHom_refl, Category.id_comp]
    rfl

/-- At the truncation degree the zero row comparison has an identity component
under its object identification. -/
theorem isIso_boundaryToZeroRow_app_top {n : ℕ} (x : DegreeBound n) (hx : ¬ x.obj.len < n) :
    IsIso ((boundaryToZeroRow n).app x) := by
  let F := (Functor.const (DegreeBound n)).obj ⦋0⦌
  have h : (boundaryZeroRow n).obj x = (truncatedZeroRow n).obj x :=
    Prod.ext (firstObj_top F hx) rfl
  have e : (boundaryToZeroRow n).app x = eqToHom h := by
    apply Prod.hom_ext
    · change (firstToOriginal F).app x = (eqToHom h).1
      rw [eqToHom_fst]
      simp only [firstToOriginal, dite_eq_right hx]
    · change 𝟙 _ = (eqToHom h).2
      rw [eqToHom_snd, eqToHom_refl]
  rw [e]
  infer_instance

/-- The left vertical arrow of the ordinary indexing square. -/
def boundaryDiagonalToZeroRow (n : ℕ) : boundaryDiagonal n ⟶ boundaryZeroRow n :=
  NatTrans.prod' (boundaryFirstMap (toZero n)) (𝟙 _)

/-- The right vertical arrow of the ordinary indexing square. -/
abbrev truncatedDiagonalToZeroRow (n : ℕ) : truncatedDiagonal n ⟶ truncatedZeroRow n :=
  Functor.whiskerLeft (truncatedSimplex n) diagonalToZeroRow

/-- The literal indexing transformations commute before taking opposite nerves. -/
theorem indexingSquare (n : ℕ) :
    boundaryToDiagonal n ≫ truncatedDiagonalToZeroRow n =
      boundaryDiagonalToZeroRow n ≫ boundaryToZeroRow n := by
  apply NatTrans.ext
  funext x
  apply Prod.hom_ext
  · by_cases hx : x.obj.len < n
    · exact (firstInitial (truncatedSimplex n) hx).hom_ext _ _
    · change (firstToOriginal (truncatedSimplex n)).app x ≫
          AugmentedSimplexCategory.inclusion.map (toZero n x) =
        (boundaryFirstMap (F := truncatedSimplex n)
          (G := (Functor.const (DegreeBound n)).obj ⦋0⦌) (toZero n)).app x ≫
          (firstToOriginal _).app x
      simp only [firstToOriginal, boundaryFirstMap, dite_eq_right hx, Category.assoc, eqToHom_trans,
        eqToHom_refl, Category.comp_id]
  · rfl

/-- In the top degree, select the first vertex of the Čech simplex.
All maps between top-degree semisimplices are identities, so this choice
extends to a natural transformation over the entire boundary diagram. -/
def boundaryZeroRowToDiagonal (n : ℕ) : boundaryZeroRow n ⟶ boundaryDiagonal n :=
  NatTrans.prod' (boundaryFirstMap (fun x ↦
    SimplexCategory.const ⦋0⦌ ((truncatedSimplex n).obj x) 0)) (𝟙 _)

/-- The chosen Čech projection splits the modified diagonal-to-row map
after passing to opposites. -/
theorem boundarySplit (n : ℕ) :
    boundaryZeroRowToDiagonal n ≫ boundaryDiagonalToZeroRow n = 𝟙 (boundaryZeroRow n) := by
  apply NatTrans.ext
  funext x
  apply Prod.hom_ext
  · by_cases hx : x.obj.len < n
    · exact (firstInitial ((Functor.const (DegreeBound n)).obj ⦋0⦌) hx).hom_ext _ _
    · let F := (Functor.const (DegreeBound n)).obj ⦋0⦌
      let G := truncatedSimplex n
      change (boundaryFirstMap (F := F) (G := G)
          (fun y ↦ SimplexCategory.const ⦋0⦌ (G.obj y) 0)).app x ≫
        (boundaryFirstMap (F := G) (G := F) (toZero n)).app x = 𝟙 (firstObj F x)
      simp only [boundaryFirstMap, dite_eq_right hx, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      have h : SimplexCategory.const ⦋0⦌ (G.obj x) 0 ≫ toZero n x = 𝟙 ⦋0⦌ := by
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext i
        exact @Subsingleton.elim (Fin 1) _ _ _
      rw [← Functor.map_comp_assoc, h]
      change eqToHom (firstObj_top F hx) ≫
        AugmentedSimplexCategory.inclusion.map (𝟙 (F.obj x)) ≫
          eqToHom (firstObj_top F hx).symm = 𝟙 (firstObj F x)
      rw [AugmentedSimplexCategory.inclusion.map_id, Category.id_comp, eqToHom_trans,
        eqToHom_refl]
  · change 𝟙 ((truncatedSimplex n).obj x) ≫ 𝟙 _ = 𝟙 _
    exact Category.id_comp _

private theorem map_crossing {n : ℕ} (F : DegreeBound n ⥤ SimplexCategory)
    {x y : DegreeBound n} (hx : x.obj.len < n) (hy : ¬ y.obj.len < n) (f : x ⟶ y) :
    ((first F).prod' (truncatedSimplex n)).map f ≍
      ((WithInitial.homTo (F.obj y), (truncatedSimplex n).map f) :
        ((WithInitial.star, (truncatedSimplex n).obj x) : CechIndex) ⟶
          (.of (F.obj y), (truncatedSimplex n).obj y)) := by
  have hx' : ((first F).prod' (truncatedSimplex n)).obj x =
      (.star, (truncatedSimplex n).obj x) := Prod.ext (firstObj_lt F hx) rfl
  have hy' : ((first F).prod' (truncatedSimplex n)).obj y =
      (.of (F.obj y), (truncatedSimplex n).obj y) := Prod.ext (firstObj_top F hy) rfl
  apply (conj_eqToHom_iff_heq _ _ hx' hy').1
  apply Prod.hom_ext
  · exact (firstInitial F hx).hom_ext _ _
  · change (truncatedSimplex n).map f =
      (eqToHom hx').2 ≫ (truncatedSimplex n).map f ≫ (eqToHom hy'.symm).2
    rw [eqToHom_snd, eqToHom_snd, eqToHom_refl, eqToHom_refl,
      Category.id_comp, Category.comp_id]

/-- A face into degree `n` from below the bound has first coordinate
`∅ ⟶ [n]` in the modified diagonal and retains its actual ordinal map. -/
theorem boundaryDiagonal_map_crossing {n : ℕ} {x y : DegreeBound n}
    (hx : x.obj.len < n) (hy : y.obj.len = n) (f : x ⟶ y) :
    (boundaryDiagonal n).map f ≍
      ((WithInitial.homTo ((truncatedSimplex n).obj y), (truncatedSimplex n).map f) :
        ((WithInitial.star, (truncatedSimplex n).obj x) : CechIndex) ⟶
          (.of ((truncatedSimplex n).obj y), (truncatedSimplex n).obj y)) :=
  map_crossing _ hx (by simpa only [hy] using Nat.lt_irrefl n) f

/-- The same face has first coordinate `∅ ⟶ [0]` in the modified zero row. -/
theorem boundaryZeroRow_map_crossing {n : ℕ} {x y : DegreeBound n}
    (hx : x.obj.len < n) (hy : y.obj.len = n) (f : x ⟶ y) :
    (boundaryZeroRow n).map f ≍
      ((WithInitial.homTo ⦋0⦌, (truncatedSimplex n).map f) :
        ((WithInitial.star, (truncatedSimplex n).obj x) : CechIndex) ⟶
          (.of ⦋0⦌, (truncatedSimplex n).obj y)) :=
  map_crossing ((Functor.const _).obj ⦋0⦌) hx (by simpa only [hy] using Nat.lt_irrefl n) f

end HigherToposTheory.CoskeletalHypercoverEffectivity

end
