module

public import HigherToposTheory.Chapter2.CategoricalFibrationInnerFibration
public import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.FatJoinGeneral
import HigherToposTheory.Chapter4.PointwiseKanExtensionColimits
import HigherToposTheory.Chapter4.PointwiseKanExtensionProduct
import HigherToposTheory.Chapter4.RelativeColimitConeKan
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import LeanFormalizations.Quasicategories.CategoricalProducts
import LeanFormalizations.Quasicategories.InnerAnodyneVertices
import LeanFormalizations.Quasicategories.QuasicategoryReplacement
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms

/-!
# Relative colimits on a product of right cones

[HTT Lemma 5.5.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=481)
(April 2017, printed pp. 463–464).
The two orders of taking relative colimits are compared by restricting
the original diagram to cones with its original joint apex.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped CategoryTheory.Prod Simplicial
open LeanFormalizations.Quasicategories
  (simplicialJoinAssociator simplicialJoinInl_comp_associator simplicialJoinMapInl_comp_associator
    simplicialJoinMapInr_comp_associator rightAnodyneExtensions_simplicialJoinInr_point)

universe u

namespace HigherToposTheory

noncomputable section

local notation "P" => (Δ[0] : SSet)
local notation "Cone[" K "]" => simplicialJoin K P
local notation "base[" K "]" => simplicialJoinInl K P
local notation "apex[" K "]" => simplicialJoinInr K P
local notation "toPoint" => stdSimplex.isTerminalObj₀.from

private abbrev coneMap {X Y : SSet.{u}} (f : X ⟶ Y) : Cone[X] ⟶ Cone[Y] :=
  simplicialJoinBifunctor.map (f ×ₘ 𝟙 P)

private theorem coneMap_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    coneMap (f ≫ g) = coneMap f ≫ coneMap g := by
  dsimp only [coneMap]
  rw [← Functor.map_comp, prod_comp, Category.id_comp]

private theorem base_coneMap {X Y : SSet.{u}} (f : X ⟶ Y) :
    base[X] ≫ coneMap f = f ≫ base[Y] :=
  simplicialJoinInl_naturality f (𝟙 P)

private theorem apex_coneMap {X Y : SSet.{u}} (f : X ⟶ Y) :
    apex[X] ≫ coneMap f = apex[Y] :=
  (simplicialJoinInr_naturality f (𝟙 P)).trans (Category.id_comp _)

private theorem toPoint_comp {A B : SSet.{u}} (f : A ⟶ B) :
    f ≫ toPoint B = toPoint A :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem const_eq_toPoint {A B : SSet.{u}} (y : P ⟶ B) :
    (SSet.const (SSet.yonedaEquiv y) : A ⟶ B) = toPoint A ≫ y := by
  calc
    _ = toPoint A ≫ SSet.const (SSet.yonedaEquiv y) := (SSet.comp_const _ _).symm
    _ = _ := by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

private def foldRightCone (K : SSet.{u}) : Cone[Cone[K]] ⟶ Cone[K] :=
  (simplicialJoinAssociator K P P).hom ≫
    simplicialJoinBifunctor.map (𝟙 K ×ₘ toPoint (Cone[P]))

private theorem base_foldRightCone (K : SSet.{u}) :
    base[Cone[K]] ≫ foldRightCone K = 𝟙 (Cone[K]) := by
  unfold foldRightCone
  change LeanFormalizations.Quasicategories.simplicialJoinInl _ _ ≫
    (simplicialJoinAssociator K P P).hom ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _ = _
  rw [← Category.assoc, simplicialJoinInl_comp_associator, ← Functor.map_comp,
    prod_comp, Category.id_comp, stdSimplex.isTerminalObj₀.hom_ext
      (LeanFormalizations.Quasicategories.simplicialJoinInl P P ≫ _) (𝟙 P), ← prod_id]
  exact LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _

private theorem coneMap_base_foldRightCone (K : SSet.{u}) :
    coneMap (base[K]) ≫ foldRightCone K = 𝟙 (Cone[K]) := by
  unfold foldRightCone
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (LeanFormalizations.Quasicategories.simplicialJoinInl K P ×ₘ 𝟙 P) ≫
    (simplicialJoinAssociator K P P).hom ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map _ = _
  rw [← Category.assoc, simplicialJoinMapInl_comp_associator, ← Functor.map_comp,
    prod_comp, Category.id_comp, stdSimplex.isTerminalObj₀.hom_ext
      (LeanFormalizations.Quasicategories.simplicialJoinInr P P ≫ _) (𝟙 P), ← prod_id]
  exact LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map_id _

private theorem coneMap_apex_foldRightCone (K : SSet.{u}) :
    coneMap (apex[K]) ≫ foldRightCone K = toPoint (Cone[P]) ≫ apex[K] := by
  unfold foldRightCone
  change LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    (LeanFormalizations.Quasicategories.simplicialJoinInr K P ×ₘ 𝟙 P) ≫
    (simplicialJoinAssociator K P P).hom ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 K ×ₘ toPoint (LeanFormalizations.Quasicategories.simplicialJoin P P)) =
      toPoint (LeanFormalizations.Quasicategories.simplicialJoin P P) ≫
        LeanFormalizations.Quasicategories.simplicialJoinInr K P
  rw [← Category.assoc, simplicialJoinMapInr_comp_associator,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]

private theorem coneMap_comp_foldRightCone {A B : SSet.{u}} (f : A ⟶ B) :
    coneMap (f ≫ base[B]) ≫ foldRightCone B = coneMap f := by
  rw [coneMap_comp, Category.assoc, coneMap_base_foldRightCone, Category.comp_id]

private theorem coneMap_const_foldRightCone {A B : SSet.{u}} :
    coneMap (toPoint A ≫ apex[B]) ≫ foldRightCone B = toPoint (Cone[A]) ≫ apex[B] := by
  rw [coneMap_comp, Category.assoc, coneMap_apex_foldRightCone, ← Category.assoc, toPoint_comp]

/-- The right cone on a diagram in the product, with both original cone points as apex. -/
private def coneIntoProduct {A X Y : SSet.{u}} (f : A ⟶ Cone[X]) (g : A ⟶ Cone[Y]) :
    Cone[A] ⟶ Cone[X] ⊗ Cone[Y] :=
  lift (coneMap f ≫ foldRightCone X) (coneMap g ≫ foldRightCone Y)

private theorem base_coneIntoProduct {A X Y : SSet.{u}} (f : A ⟶ Cone[X]) (g : A ⟶ Cone[Y]) :
    base[A] ≫ coneIntoProduct f g = lift f g := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [coneIntoProduct, Category.assoc, lift_fst]
    rw [← Category.assoc, base_coneMap, Category.assoc, base_foldRightCone, Category.comp_id]
  · simp only [coneIntoProduct, Category.assoc, lift_snd]
    rw [← Category.assoc, base_coneMap, Category.assoc, base_foldRightCone, Category.comp_id]

private theorem coneMap_coneIntoProduct {A B X Y : SSet.{u}} (i : A ⟶ B)
    (f : B ⟶ Cone[X]) (g : B ⟶ Cone[Y]) :
    coneMap i ≫ coneIntoProduct f g = coneIntoProduct (i ≫ f) (i ≫ g) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [coneIntoProduct, Category.assoc, lift_fst, coneMap_comp]
  · simp only [coneIntoProduct, Category.assoc, lift_snd, coneMap_comp]

private theorem relativeColimit_iff_of_cofinal {A B C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] (q : C ⟶ D) [InnerFibration q]
    {i : A ⟶ B} (hi : IsCofinal i) (c : Cone[B] ⟶ C) :
    IsRelativeColimitDiagram q c ↔ IsRelativeColimitDiagram q (coneMap i ≫ c) :=
  trivialKanFibrations_simplicialUndercategoryRelativeComparison_iff_of_isCofinal q hi c
private abbrev secondSlice {B : SSet.{u}} (A : SSet.{u}) (y : P ⟶ B) : A ⟶ A ⊗ B :=
  lift (𝟙 A) (toPoint A ≫ y)

private abbrev firstSlice {A : SSet.{u}} (x : P ⟶ A) (B : SSet.{u}) : B ⟶ A ⊗ B :=
  lift (toPoint B ≫ x) (𝟙 B)

private theorem firstSlice_braiding {A : SSet.{u}} (x : P ⟶ A) (B : SSet.{u}) :
    secondSlice B x ≫ (β_ B A).hom = firstSlice x B := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem isCofinal_apex (A : SSet.{u}) : IsCofinal (apex[A]) :=
  isCofinal_of_isRightAnodyne ((isRightAnodyne_iff_rightAnodyneExtensions _).2
    (rightAnodyneExtensions_simplicialJoinInr_point A))

private theorem isCofinal_firstSlice_apex (A B : SSet.{u}) :
    IsCofinal (firstSlice (apex[A]) B) := by
  let e : B ≅ B ⊗ P :=
    { hom := lift (𝟙 B) (toPoint B)
      inv := fst _ _
      hom_inv_id := lift_fst _ _
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hw : e.hom ≫ B ◁ apex[A] = secondSlice B (apex[A]) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [e]
  rw [← firstSlice_braiding, ← hw]
  let : IsIso e.hom := e.isIso_hom
  exact ((isCofinal_of_isIso e.hom).comp ((isCofinal_apex A).whiskerLeft B)).comp
    (isCofinal_of_isIso (β_ B Cone[A]).hom)

private theorem quasicategory_tensor (A B : SSet.{u}) [A.Quasicategory] [B.Quasicategory] :
    (A ⊗ B).Quasicategory := by
  constructor
  intro n i f hi₀ hiₙ
  obtain ⟨a, ha⟩ := SSet.Quasicategory.hornFilling hi₀ hiₙ (f ≫ fst A B)
  obtain ⟨b, hb⟩ := SSet.Quasicategory.hornFilling hi₀ hiₙ (f ≫ snd A B)
  refine ⟨lift a b, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · simpa using ha
  · simpa using hb

open PointwiseKanExtension in
/-- Pointwise extension along one factor makes the product cone colimiting
exactly when the corresponding apex slice is colimiting. -/
private theorem isRelativeColimitDiagram_firstApex_iff {X Y C D : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    (q : C ⟶ D) [InnerFibration q] (p : Cone[X] ⊗ Cone[Y] ⟶ C)
    (h : ∀ y : P ⟶ Y, IsRelativeColimitDiagram q
      (secondSlice Cone[X] (y ≫ base[Y]) ≫ p)) :
    IsRelativeColimitDiagram q (firstSlice (apex[X]) Cone[Y] ≫ p) ↔
      IsRelativeColimitDiagram q
        (coneIntoProduct (fst X Y ≫ base[X]) (snd X Y ≫ base[Y]) ≫ p) := by
  let : (P : SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 P) stdSimplex.isTerminalObj₀).2
      ⟨innerFibrations.of_isIso _⟩
  let : Cone[X].Quasicategory := quasicategory_simplicialJoin X P
  let : (Cone[X] ⊗ Y).Quasicategory := quasicategory_tensor _ _
  let f := fst Cone[X] Y
  let g := snd Cone[X] Y ≫ base[Y]
  let F := lift f g ≫ p
  let c := coneIntoProduct f g ≫ p
  have hc : base[Cone[X] ⊗ Y] ≫ c = F := by
    rw [← Category.assoc, base_coneIntoProduct]
  have hKan := (isPointwiseRelativeLeftKanExtension_product_iff (rightConeBaseObjects X) q F).2
    (fun y ↦ by
      let yMap := (SSet.yonedaEquiv.symm y : P ⟶ Y)
      let F' := parameterFiber y Cone[X] ≫ F
      have hF' : F' = secondSlice Cone[X] (yMap ≫ base[Y]) ≫ p := by
        change lift (𝟙 Cone[X]) (SSet.const y) ≫ (lift f g ≫ p) = _
        rw [show SSet.const y = toPoint Cone[X] ≫ yMap from by
          simpa only [yMap, Equiv.apply_symm_apply] using const_eq_toPoint (A := Cone[X]) yMap]
        -- The parameter inclusion has the prescribed second coordinate.
        rw [← Category.assoc]
        rfl
      have hb : (rightConeBaseIso X).inv ≫ (base[X] ≫ F') =
          (fullSubcategory _ (rightConeBaseObjects X)).ι ≫ F' := by
        rw [← Category.assoc, rightConeBaseIso_inv_diagram]
      rw [← hb]
      apply (isPointwiseRelativeLeftKanExtension_rightCone_iff
        q (base[X] ≫ F') (F' ≫ q) F' rfl rfl).2
      rw [hF']
      exact h yMap)
  have hrestr := isRelativeColimit_iff_restrict_of_pointwiseRelativeLeftKanExtension hKan c hc
  let e := (rightConeBaseIso X) ⊗ᵢ Iso.refl Y
  let e' := e ≪≫ productFullSubcategoryIso (rightConeBaseObjects X) Y
  have he' : e'.hom ≫ (fullSubcategory _ (productFullProperty (rightConeBaseObjects X) Y)).ι =
      base[X] ▷ Y := by
    change (e.hom ≫ _) ≫ _ = _
    simp only [Category.assoc, productFullSubcategoryIso_hom_ι]
    change ((rightConeBaseIso X).hom ⊗ₘ 𝟙 Y) ≫
      ((fullSubcategory _ (rightConeBaseObjects X)).ι ⊗ₘ 𝟙 Y) = _
    rw [tensorHom_comp_tensorHom, rightConeBaseIso_hom_ι, Category.id_comp, tensorHom_id]
  have hbase : coneMap (base[X] ▷ Y) ≫ c =
      coneIntoProduct (fst X Y ≫ base[X]) (snd X Y ≫ base[Y]) ≫ p := by
    dsimp only [c]
    rw [← Category.assoc, coneMap_coneIntoProduct]
    simp [f, g]
  have hfromApex : coneMap (firstSlice (apex[X]) Y) ≫ c =
      firstSlice (apex[X]) Cone[Y] ≫ p := by
    dsimp only [c]
    rw [← Category.assoc, coneMap_coneIntoProduct]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [coneIntoProduct, f, lift_fst]
      rw [coneMap_const_foldRightCone]
    · simp only [coneIntoProduct, g, firstSlice, lift_snd, lift_snd_assoc, Category.id_comp,
        coneMap_base_foldRightCone]
  calc
    IsRelativeColimitDiagram q (firstSlice (apex[X]) Cone[Y] ≫ p) ↔
        IsRelativeColimitDiagram q c := by
      rw [← hfromApex]
      exact (relativeColimit_iff_of_cofinal q (isCofinal_firstSlice_apex X Y) c).symm
    _ ↔ IsRelativeColimitDiagram q (coneMap (base[X] ▷ Y) ≫ c) := by
      have h₀ : IsRelativeColimitDiagram q c ↔
          IsRelativeColimitDiagram q (coneMap
            (fullSubcategory _ (productFullProperty (rightConeBaseObjects X) Y)).ι ≫ c) := by
        exact hrestr
      rw [← he', coneMap_comp, Category.assoc]
      exact h₀.trans (relativeColimit_iff_of_cofinal q (isCofinal_of_isIso e'.hom) _)
    _ ↔ _ := by rw [hbase]
private theorem isRelativeColimitDiagram_productRightCones_quasicategory {X Y C D : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    (q : C ⟶ D) [InnerFibration q] (p : Cone[X] ⊗ Cone[Y] ⟶ C)
    (h₁ : ∀ x : P ⟶ Cone[X], IsRelativeColimitDiagram q (firstSlice x Cone[Y] ≫ p))
    (h₂ : ∀ y : P ⟶ Y, IsRelativeColimitDiagram q (secondSlice Cone[X] (y ≫ base[Y]) ≫ p)) :
    IsRelativeColimitDiagram q (secondSlice Cone[X] (apex[Y]) ≫ p) := by
  let f := fst X Y ≫ base[X]
  let g := snd X Y ≫ base[Y]
  let s := (β_ Cone[Y] Cone[X]).hom
  let b := (β_ Y X).hom
  have hxy : IsRelativeColimitDiagram q (coneIntoProduct f g ≫ p) :=
    (isRelativeColimitDiagram_firstApex_iff q p h₂).1 (h₁ (apex[X]))
  have hswap : coneMap b ≫ coneIntoProduct f g =
      coneIntoProduct (fst Y X ≫ base[Y]) (snd Y X ≫ base[X]) ≫ s := by
    rw [coneMap_coneIntoProduct]
    apply CartesianMonoidalCategory.hom_ext <;> simp [f, g, s, b, coneIntoProduct]
  have hyx : IsRelativeColimitDiagram q
      (coneIntoProduct (fst Y X ≫ base[Y]) (snd Y X ≫ base[X]) ≫ (s ≫ p)) := by
    have h := (relativeColimit_iff_of_cofinal q (isCofinal_of_isIso b) _).1 hxy
    rwa [← Category.assoc, hswap, Category.assoc] at h
  have hslices : ∀ x : P ⟶ X, IsRelativeColimitDiagram q
      (secondSlice Cone[Y] (x ≫ base[X]) ≫ (s ≫ p)) := by
    intro x
    rw [← Category.assoc, show s = (β_ Cone[Y] Cone[X]).hom from rfl, firstSlice_braiding]
    exact h₁ _
  have h := (isRelativeColimitDiagram_firstApex_iff q (s ≫ p) hslices).2 hyx
  have hApex : firstSlice (apex[Y]) Cone[X] ≫ s = secondSlice Cone[X] (apex[Y]) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [s]
  rwa [← Category.assoc, hApex] at h

private theorem secondSlice_tensorHom {A A' B B' : SSet.{u}}
    (a : A ⟶ A') (b : B ⟶ B') (y : P ⟶ B) :
    secondSlice A y ≫ (a ⊗ₘ b) = a ≫ secondSlice A' (y ≫ b) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, tensorHom_snd, secondSlice, lift_snd, lift_snd_assoc]
    rw [← Category.assoc a, toPoint_comp]

private theorem firstSlice_tensorHom {A A' B B' : SSet.{u}}
    (a : A ⟶ A') (b : B ⟶ B') (x : P ⟶ A) :
    firstSlice x B ≫ (a ⊗ₘ b) = b ≫ firstSlice (x ≫ a) B' := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, tensorHom_fst, firstSlice, lift_fst, lift_fst_assoc]
    rw [← Category.assoc b, toPoint_comp]
  · simp

private theorem mono_tensorHom {A A' B B' : SSet.{u}}
    (a : A ⟶ A') (b : B ⟶ B') [Mono a] [Mono b] : Mono (a ⊗ₘ b) := by
  constructor
  intro S f g h
  apply CartesianMonoidalCategory.hom_ext
  · apply (cancel_mono a).1
    simpa only [Category.assoc, tensorHom_fst] using congrArg (· ≫ fst A' B') h
  · apply (cancel_mono b).1
    simpa only [Category.assoc, tensorHom_snd] using congrArg (· ≫ snd A' B') h

private theorem exists_point_factor {A B : SSet.{u}} {f : A ⟶ B}
    (hf : Function.Surjective (f.app (op ⦋0⦌))) (x : P ⟶ B) :
    ∃ y : P ⟶ A, y ≫ f = x := by
  obtain ⟨y, hy⟩ := hf (SSet.yonedaEquiv x)
  refine ⟨SSet.yonedaEquiv.symm y, SSet.yonedaEquiv.injective ?_⟩
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hy]

private theorem exists_point_factor_coneMap {A B : SSet.{u}} {f : A ⟶ B}
    (hf : Function.Surjective (f.app (op ⦋0⦌))) (x : P ⟶ Cone[B]) :
    ∃ y : P ⟶ Cone[A], y ≫ coneMap f = x := by
  rcases simplicialJoin_vertex_mem_range B P (SSet.yonedaEquiv x) with ⟨b, hb⟩ | ⟨z, hz⟩
  · have h : SSet.yonedaEquiv.symm b ≫ base[B] = x := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hb]
    obtain ⟨y, hy⟩ := exists_point_factor hf (SSet.yonedaEquiv.symm b)
    exact ⟨y ≫ base[A], by rw [Category.assoc, base_coneMap, ← Category.assoc, hy, h]⟩
  · have h : SSet.yonedaEquiv.symm z ≫ apex[B] = x := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hz]
    exact ⟨SSet.yonedaEquiv.symm z ≫ apex[A], by rw [Category.assoc, apex_coneMap, h]⟩

/-- **HTT Lemma 5.5.2.3.** In a diagram on a product of two right cones over a
categorical fibration, suppose that each first-coordinate slice is relatively
colimiting and each second-coordinate slice at a vertex of the original second
diagram is relatively colimiting. Then the slice at the second cone point is
also relatively colimiting. Both original diagram shapes are arbitrary
simplicial sets. -/
theorem isRelativeColimitDiagram_productRightCones
    {X Y C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (q : C ⟶ D) (hq : SimplicialMap.IsCategoricalFibration q)
    (p : Cone[X] ⊗ Cone[Y] ⟶ C)
    (h₁ : ∀ x : P ⟶ Cone[X], IsRelativeColimitDiagram q
      (lift (toPoint Cone[Y] ≫ x) (𝟙 Cone[Y]) ≫ p))
    (h₂ : ∀ y : P ⟶ Y, IsRelativeColimitDiagram q
      (lift (𝟙 Cone[X]) (toPoint Cone[X] ≫ y ≫ base[Y]) ≫ p)) :
    IsRelativeColimitDiagram q
      (lift (𝟙 Cone[X]) (toPoint Cone[X] ≫ apex[Y]) ≫ p) := by
  let : InnerFibration q := hq.innerFibration
  let X' := quasicategoryReplacement.obj X
  let Y' := quasicategoryReplacement.obj Y
  let i : X ⟶ X' := quasicategoryReplacementUnit.app X
  let j : Y ⟶ Y' := quasicategoryReplacementUnit.app Y
  let : X'.Quasicategory := quasicategoryReplacement_quasicategory X
  let : Y'.Quasicategory := quasicategoryReplacement_quasicategory Y
  have hi : innerAnodyneExtensions i := innerAnodyneExtensions_quasicategoryReplacementUnit X
  have hj : innerAnodyneExtensions j := innerAnodyneExtensions_quasicategoryReplacementUnit Y
  let : Mono i := anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ hi)
  let : Mono j := anodyneExtensions_le_monomorphisms _ (innerAnodyneExtensions_le _ hj)
  let : Mono (coneMap i) := LeanFormalizations.Quasicategories.simplicialJoin_map_mono i (𝟙 P)
  let : Mono (coneMap j) := LeanFormalizations.Quasicategories.simplicialJoin_map_mono j (𝟙 P)
  have hi' : categoricalEquivalences (coneMap i) :=
    categoricalEquivalences_simplicialJoin_map hi.categoricalEquivalence
      (categoricalEquivalences.id_mem P)
  have hj' : categoricalEquivalences (coneMap j) :=
    categoricalEquivalences_simplicialJoin_map hj.categoricalEquivalence
      (categoricalEquivalences.id_mem P)
  let m := coneMap i ⊗ₘ coneMap j
  have hm : categoricalEquivalences m := hi'.tensorHom hj'
  let sq : CommSq p m (terminal.from C) (terminal.from (Cone[X'] ⊗ Cone[Y'])) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := (((quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance)
    m ⟨mono_tensorHom (coneMap i) (coneMap j), hm⟩).sq_hasLift sq |>.exists_lift
  let p' := l.l
  have hp' : m ≫ p' = p := l.fac_left
  have hip : IsCofinal i := isCofinal_of_isCategoricalEquivalence
    (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hi)
  have hjp : IsCofinal j := isCofinal_of_isCategoricalEquivalence
    (SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions hj)
  have h₁' : ∀ x' : P ⟶ Cone[X'], IsRelativeColimitDiagram q (firstSlice x' Cone[Y'] ≫ p') := by
    intro x'
    obtain ⟨x, rfl⟩ := exists_point_factor_coneMap (f := i) (innerAnodyneExtensions.bijective_app_zero hi).2 x'
    apply (relativeColimit_iff_of_cofinal q hjp _).2
    rw [← Category.assoc, ← firstSlice_tensorHom, Category.assoc, hp']
    exact h₁ x
  have h₂' : ∀ y' : P ⟶ Y',
      IsRelativeColimitDiagram q (secondSlice Cone[X'] (y' ≫ base[Y']) ≫ p') := by
    intro y'
    obtain ⟨y, rfl⟩ := exists_point_factor (f := j) (innerAnodyneExtensions.bijective_app_zero hj).2 y'
    apply (relativeColimit_iff_of_cofinal q hip _).2
    rw [Category.assoc y j, ← base_coneMap, ← Category.assoc y, ← Category.assoc,
      ← secondSlice_tensorHom, Category.assoc, hp']
    simpa only [Category.assoc] using h₂ y
  have h := (relativeColimit_iff_of_cofinal q hip _).1
    (isRelativeColimitDiagram_productRightCones_quasicategory q p' h₁' h₂')
  rw [← apex_coneMap j, ← Category.assoc, ← secondSlice_tensorHom, Category.assoc, hp'] at h
  exact h

end

end HigherToposTheory
