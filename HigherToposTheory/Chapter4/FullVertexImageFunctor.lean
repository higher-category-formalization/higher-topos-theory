module

public import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import LeanFormalizations.Quasicategories.CategoricalProducts

/-!
# The functorial full vertex image

[HTT Remark 1.2.11.1, printed p. 44](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=62).
The full subcomplex on the image of the original vertex function agrees
with the actual pullback along the nerve of the ordinary full subcategory.
Both presentations and the two legs of the factorization are natural.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

noncomputable section

variable {C D : SSet.{u}}

/-- The object predicate of the ordinary full subcategory on the vertex image. -/
abbrev fullVertexImageObjects (f : C ⟶ D) : ObjectProperty D.HomotopyCategory :=
  fun y ↦ SSet.HomotopyCategory.objEquiv y ∈ Set.range (f.app (op ⦋0⦌))

/-- The full subcomplex is determined by its vertices. -/
theorem fullSubcategory_eq_of_vertices (P Q : ObjectProperty C.HomotopyCategory)
    (h : ∀ x : C _⦋0⦌, x ∈ (fullSubcategory C P).obj (op ⦋0⦌) ↔
      x ∈ (fullSubcategory C Q).obj (op ⦋0⦌)) : fullSubcategory C P = fullSubcategory C Q := by
  apply congrArg (fullSubcategory C)
  funext y
  let x := SSet.HomotopyCategory.objEquiv y
  have hy : SSet.HomotopyCategory.mk x = y := SSet.HomotopyCategory.objEquiv.injective rfl
  rw [← hy]
  exact propext ((mem_fullSubcategory_obj_zero P x).symm.trans
    ((h x).trans (mem_fullSubcategory_obj_zero Q x)))

/-- The full image contains precisely those vertices in the original map's
actual image. -/
theorem mem_fullVertexImage_vertex_iff (f : C ⟶ D) (x : D _⦋0⦌) :
    x ∈ (fullVertexImage f).obj (op ⦋0⦌) ↔ x ∈ Set.range (f.app (op ⦋0⦌)) :=
  mem_fullSubcategory_obj_zero (fullVertexImageObjects f) x

private theorem vertexImage_mem_map {f g : Arrow SSet.{u}} (e : f ⟶ g)
    {y : f.right _⦋0⦌} (hy : y ∈ Set.range (f.hom.app (op ⦋0⦌))) :
    e.right.app (op ⦋0⦌) y ∈ Set.range (g.hom.app (op ⦋0⦌)) := by
  obtain ⟨x, rfl⟩ := hy
  exact ⟨e.left.app (op ⦋0⦌) x, ConcreteCategory.congr_hom (congr_app e.w (op ⦋0⦌)) x⟩

/-- A commuting square maps the original full images by restriction of its
actual right side. -/
def fullVertexImageMap {f g : Arrow SSet.{u}} (e : f ⟶ g) :
    (fullVertexImage f.hom : SSet.{u}) ⟶ (fullVertexImage g.hom : SSet.{u}) :=
  Subcomplex.lift ((fullVertexImage f.hom).ι ≫ e.right)
    (range_le_fullSubcategory_of_vertices (fullVertexImageObjects g.hom) _ (fun y ↦
      vertexImage_mem_map e ((mem_fullVertexImage_vertex_iff f.hom y.val).1 y.property)))

@[reassoc (attr := simp)]
theorem fullVertexImageMap_ι {f g : Arrow SSet.{u}} (e : f ⟶ g) :
    fullVertexImageMap e ≫ (fullVertexImage g.hom).ι = (fullVertexImage f.hom).ι ≫ e.right :=
  Subcomplex.lift_ι _ _

/-- The original map into its full image is natural on literal commuting
squares of simplicial sets. -/
@[reassoc]
theorem toFullVertexImage_naturality {f g : Arrow SSet.{u}} (e : f ⟶ g) :
    toFullVertexImage f.hom ≫ fullVertexImageMap e = e.left ≫ toFullVertexImage g.hom := by
  apply (cancel_mono (fullVertexImage g.hom).ι).1
  simpa only [Category.assoc, fullVertexImageMap_ι, toFullVertexImage_ι, toFullVertexImage_ι_assoc]
    using e.w.symm

/-- The full vertex image is functorial on the actual arrow category. -/
def fullVertexImageFunctor : Arrow SSet.{u} ⥤ SSet.{u} where
  obj f := fullVertexImage f.hom
  map := fullVertexImageMap
  map_id f := by
    apply (cancel_mono (fullVertexImage f.hom).ι).1
    simpa only [fullVertexImageMap_ι, Arrow.id_right, Category.id_comp] using
      Category.comp_id (fullVertexImage f.hom).ι
  map_comp e e' := by
    apply (cancel_mono (fullVertexImage _).ι).1
    simp only [Category.assoc, fullVertexImageMap_ι, fullVertexImageMap_ι_assoc, Arrow.comp_right]

/-- The ordinary full subcategories in the homotopy categories restrict the
actual functor induced by the right side of the square. -/
def fullVertexImageHomotopyMap {f g : Arrow SSet.{u}} (e : f ⟶ g) :
    (fullVertexImageObjects f.hom).FullSubcategory ⥤ (fullVertexImageObjects g.hom).FullSubcategory :=
  (fullVertexImageObjects g.hom).lift ((fullVertexImageObjects f.hom).ι ⋙
    SSet.mapHomotopyCategory e.right) (fun y ↦
      vertexImage_mem_map e (y := SSet.HomotopyCategory.objEquiv y.obj) y.property)

/-- The literal map between the two pullbacks along the homotopy-category
nerve, induced by this simplicial square. -/
def fullVertexImagePullbackMap {f g : Arrow SSet.{u}} (e : f ⟶ g) :
    fullSubcategoryPullback f.right (fullVertexImageObjects f.hom) ⟶
      fullSubcategoryPullback g.right (fullVertexImageObjects g.hom) :=
  pullback.map (nerveAdjunction.unit.app f.right) (fullSubcategoryNerveInclusion _ _)
    (nerveAdjunction.unit.app g.right) (fullSubcategoryNerveInclusion _ _)
    e.right (nerveMap (fullVertexImageHomotopyMap e))
    (nerveMap (SSet.mapHomotopyCategory e.right))
    (nerveAdjunction.unit.naturality e.right).symm rfl

@[reassoc (attr := simp)]
theorem fullVertexImagePullbackMap_fst {f g : Arrow SSet.{u}} (e : f ⟶ g) :
    fullVertexImagePullbackMap e ≫ pullback.fst _ _ = pullback.fst _ _ ≫ e.right :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem fullVertexImagePullbackMap_snd {f g : Arrow SSet.{u}} (e : f ⟶ g) :
    fullVertexImagePullbackMap e ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ nerveMap (fullVertexImageHomotopyMap e) :=
  pullback.lift_snd _ _ _

/-- The first projection of the literal pullback is its inclusion in the target. -/
def fullVertexImagePullbackInclusion (f : Arrow SSet.{u}) :
    fullSubcategoryPullback f.right (fullVertexImageObjects f.hom) ⟶ f.right :=
  pullback.fst _ _

@[reassoc (attr := simp)]
theorem fullVertexImagePullbackMap_inclusion {f g : Arrow SSet.{u}} (e : f ⟶ g) :
    fullVertexImagePullbackMap e ≫ fullVertexImagePullbackInclusion g =
      fullVertexImagePullbackInclusion f ≫ e.right :=
  fullVertexImagePullbackMap_fst e

@[reassoc (attr := simp)]
theorem fullVertexImagePullbackIso_hom_inclusion (f : Arrow SSet.{u}) :
    (fullSubcategoryPullbackIso f.right (fullVertexImageObjects f.hom)).hom ≫
      fullVertexImagePullbackInclusion f = (fullVertexImage f.hom).ι :=
  fullSubcategoryPullbackIso_hom_fst _ _

private theorem fullVertexImagePullback_hom_ext (f : Arrow SSet.{u}) {T : SSet.{u}}
    {a b : T ⟶ fullSubcategoryPullback f.right (fullVertexImageObjects f.hom)}
    (h : a ≫ fullVertexImagePullbackInclusion f = b ≫ fullVertexImagePullbackInclusion f) :
    a = b := by
  let i := (fullVertexImage f.hom).ι
  let iso := fullSubcategoryPullbackIso f.right (fullVertexImageObjects f.hom)
  have hi : iso.inv ≫ i = fullVertexImagePullbackInclusion f := by
    apply (cancel_epi iso.hom).1
    rw [Iso.hom_inv_id_assoc, fullVertexImagePullbackIso_hom_inclusion]
  apply (cancel_mono iso.inv).1
  apply (cancel_mono i).1
  simpa only [Category.assoc, hi] using h

/-- The actual nerve pullbacks are functorial with the original induced maps. -/
def fullVertexImagePullbackFunctor : Arrow SSet.{u} ⥤ SSet.{u} where
  obj f := fullSubcategoryPullback f.right (fullVertexImageObjects f.hom)
  map := fullVertexImagePullbackMap
  map_id f := by
    apply fullVertexImagePullback_hom_ext f
    simp only [fullVertexImagePullbackMap_inclusion, Arrow.id_right, Category.comp_id,
      Category.id_comp]
  map_comp e e' := by
    apply fullVertexImagePullback_hom_ext _
    simp only [Category.assoc, fullVertexImagePullbackMap_inclusion,
      fullVertexImagePullbackMap_inclusion_assoc, Arrow.comp_right]

/-- The original full subcomplex and the literal ordinary nerve pullback agree
naturally. This comparison has the mounted full-subcategory isomorphisms
as its components. -/
def fullVertexImagePullbackNatIso : fullVertexImageFunctor.{u} ≅ fullVertexImagePullbackFunctor.{u} :=
  NatIso.ofComponents (fun f ↦ fullSubcategoryPullbackIso f.right (fullVertexImageObjects f.hom))
    (fun {f g} e ↦ by
      apply fullVertexImagePullback_hom_ext g
      change (fullVertexImageMap e ≫ (fullSubcategoryPullbackIso g.right _).hom) ≫
          fullVertexImagePullbackInclusion g =
        ((fullSubcategoryPullbackIso f.right _).hom ≫ fullVertexImagePullbackMap e) ≫
          fullVertexImagePullbackInclusion g
      simp only [Category.assoc, fullVertexImagePullbackIso_hom_inclusion, fullVertexImageMap_ι,
        fullVertexImagePullbackMap_inclusion, fullVertexImagePullbackIso_hom_inclusion_assoc])

/-- The original factor into the literal pullback commutes with every
commuting square of simplicial sets. -/
@[reassoc]
theorem toFullVertexImagePullback_naturality {f g : Arrow SSet.{u}} (e : f ⟶ g) :
    toFullVertexImagePullback f.hom ≫ fullVertexImagePullbackMap e =
      e.left ≫ toFullVertexImagePullback g.hom := by
  apply fullVertexImagePullback_hom_ext g
  have hf : toFullVertexImagePullback f.hom ≫ fullVertexImagePullbackInclusion f = f.hom :=
    toFullVertexImagePullback_fst f.hom
  have hg : toFullVertexImagePullback g.hom ≫ fullVertexImagePullbackInclusion g = g.hom :=
    toFullVertexImagePullback_fst g.hom
  rw [Category.assoc, fullVertexImagePullbackMap_inclusion, ← Category.assoc, hf,
    Category.assoc, hg]
  exact e.w.symm

/-- The induced comparison commutes with restriction to the full image.
These are the same restriction maps used in the idempotent-completion
universal property. -/
theorem fullVertexImageMap_precomp {f g : Arrow SSet.{u}} (e : f ⟶ g) (Z : SSet.{u}) :
    (pre e.right).app Z ≫ (pre (fullVertexImage f.hom).ι).app Z =
      (pre (fullVertexImage g.hom).ι).app Z ≫ (pre (fullVertexImageMap e)).app Z := by
  simp only [← NatTrans.comp_app, ← pre_map, fullVertexImageMap_ι]

/-- Fully faithful simplicial maps compose through their actual hom maps. -/
theorem SimplicialMap.IsFullyFaithful.comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hf hg ⊢
  intro x y
  let R := coherentRealization
  let v := coherentRealizationObjectsIso
  let Q := toSimplicialGeometricHomotopyCategory
  let : IsIso (Q.map (RightMappingComparison.realizedHomMap R v f (x := x) (y := y) rfl rfl)) := hf x y
  let : IsIso (Q.map (RightMappingComparison.realizedHomMap R v g
    (x := f.app (op ⦋0⦌) x) (y := f.app (op ⦋0⦌) y) rfl rfl)) := hg _ _
  change IsIso (Q.map (RightMappingComparison.realizedHomMap R v (f ≫ g) (x := x) (y := y) rfl rfl))
  rw [← RightMappingComparison.realizedHomMap_comp R v (f := f) (g := g) rfl
    (x := x) (y := y) rfl rfl rfl rfl rfl rfl, Q.map_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
open MonoidalCategory CartesianMonoidalCategory in
open scoped CategoryTheory.Prod in
/-- The product of two fully faithful maps between quasicategories is fully faithful.
The actual full vertex image of the product is the product of the two full images. -/
theorem SimplicialMap.IsFullyFaithful.tensorHom {A₁ B₁ A₂ B₂ : SSet.{u}}
    [A₁.Quasicategory] [B₁.Quasicategory] [A₂.Quasicategory] [B₂.Quasicategory]
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂}
    (hf₁ : SimplicialMap.IsFullyFaithful f₁) (hf₂ : SimplicialMap.IsFullyFaithful f₂) :
    SimplicialMap.IsFullyFaithful (f₁ ⊗ₘ f₂) := by
  have hProd (A B : SSet.{u}) [A.Quasicategory] [B.Quasicategory] : (A ⊗ B).Quasicategory := by
    constructor
    intro n i a h0 hn
    obtain ⟨s, hs⟩ := Quasicategory.hornFilling h0 hn (a ≫ fst A B)
    obtain ⟨t, ht⟩ := Quasicategory.hornFilling h0 hn (a ≫ snd A B)
    refine ⟨lift s t, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← hs]
    · rw [Category.assoc, lift_snd, ← ht]
  let : (A₁ ⊗ A₂).Quasicategory := hProd A₁ A₂
  let : (B₁ ⊗ B₂).Quasicategory := hProd B₁ B₂
  rw [← isCategoricalEquivalence_toFullVertexImage_iff] at hf₁ hf₂ ⊢
  let j : (fullVertexImage f₁ : SSet.{u}) ⊗ (fullVertexImage f₂ : SSet.{u}) ⟶
      (fullVertexImage (f₁ ⊗ₘ f₂) : SSet.{u}) :=
    Subcomplex.lift ((fullVertexImage f₁).ι ⊗ₘ (fullVertexImage f₂).ι)
      (range_le_fullSubcategory_of_vertices _ _ fun z ↦ by
        obtain ⟨x₁, hx₁⟩ := (mem_fullSubcategory_obj_zero _ z.1.val).1 z.1.property
        obtain ⟨x₂, hx₂⟩ := (mem_fullSubcategory_obj_zero _ z.2.val).1 z.2.property
        exact ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩)
  have hEq : toFullVertexImage (f₁ ⊗ₘ f₂) =
      (toFullVertexImage f₁ ⊗ₘ toFullVertexImage f₂) ≫ j := by
    apply (cancel_mono (fullVertexImage (f₁ ⊗ₘ f₂)).ι).1
    rw [toFullVertexImage_ι, Category.assoc, Subcomplex.lift_ι, tensorHom_comp_tensorHom,
      toFullVertexImage_ι, toFullVertexImage_ι]
  let jInv : (fullVertexImage (f₁ ⊗ₘ f₂) : SSet.{u}) ⟶
      (fullVertexImage f₁ : SSet.{u}) ⊗ (fullVertexImage f₂ : SSet.{u}) :=
    { app := fun _ ↦ ↾fun x ↦
        (⟨x.val.1, fun i ↦ by
            obtain ⟨⟨a₁, a₂⟩, ha⟩ := x.property i
            exact ⟨a₁, congrArg Prod.fst ha⟩⟩,
         ⟨x.val.2, fun i ↦ by
            obtain ⟨⟨a₁, a₂⟩, ha⟩ := x.property i
            exact ⟨a₂, congrArg Prod.snd ha⟩⟩)
      naturality := fun _ _ _ ↦ rfl }
  have hIso : IsIso j :=
    ⟨⟨jInv,
      by apply CartesianMonoidalCategory.hom_ext <;> (ext n x; rfl),
      by ext n x; rfl⟩⟩
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences] at hf₁ hf₂ ⊢
  rw [hEq]
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.tensorHom hf₁ hf₂)
    (SSet.categoricalEquivalences.of_isIso j)

/-- The fully faithful factorization in the original nerve pullback has
the prescribed two maps. -/
theorem fullyFaithful_fullVertexImagePullbackFactorization [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} (hf : SimplicialMap.IsFullyFaithful f) :
    SimplicialMap.IsCategoricalEquivalence (toFullVertexImagePullback f) ∧
      SimplicialMap.IsFullyFaithful
        (pullback.fst (nerveAdjunction.unit.app D) (fullSubcategoryNerveInclusion D (fullVertexImageObjects f))) ∧
      toFullVertexImagePullback f ≫ pullback.fst _ _ = f := by
  refine ⟨hf.isCategoricalEquivalence_toFullVertexImagePullback,
    ?_, toFullVertexImagePullback_fst f⟩
  let e := fullSubcategoryPullbackIso D (fullVertexImageObjects f)
  have h : e.inv ≫ (fullVertexImage f).ι = pullback.fst _ _ := by
    apply (cancel_epi e.hom).1
    rw [Iso.hom_inv_id_assoc, fullSubcategoryPullbackIso_hom_fst]
  rw [← h]
  exact ((SimplicialMap.isGeometricEquivalence_iff e.inv).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1.comp
      (isFullyFaithful_fullSubcategory_ι (fullVertexImageObjects f))

end

end HigherToposTheory
