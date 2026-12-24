module

public import HigherToposTheory.Chapter1.SimplicialQuillenAdjunctionCriterion
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter5.DerivedQuillenSimplicialModels
public import HigherToposTheory.Chapter5.StrictKanRectification
public import HigherToposTheory.Chapter7.BasisSheafEquivalence
public import HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
public import HigherToposTheory.Chapter7.SpacesOverBaseModel

import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter5.BifibrantCollageUniverse
import all HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse
import all HigherToposTheory.Chapter5.DerivedQuillenSimplicialModels
import all HigherToposTheory.Chapter7.SpacesOverBaseModel
import HigherToposTheory.Chapter5.SpacesDiagramClassification
import HigherToposTheory.Chapter7.StrictSheavesOfSpace

/-!
# The ∞-category of spaces over a paracompact space and Shv(X) (HTT Corollary 7.1.4.4)

Formalization of the constructions and deductions for
[HTT Corollary 7.1.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=721)
(April 9, 2017, printed p. 703): for a paracompact Hausdorff space `X` with open `Fσ` basis
`B = paracompactOpens X`, the relative singular functor `Sing_X` induces an equivalence of
`∞`-categories `N(Top^\circ_{/X}) ⟶ Shv(X)`, and in particular `N(Top^\circ_{/X})` is an `∞`-topos.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet TopologicalSpace
open HigherToposTheory.SpacesOverBaseModel
open HigherToposTheory.SplitUniverseQuillen
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Enriched whiskering helpers and bivariate simplicial nerves -/

section BivariateNerve

section EnrichedHelpers

private theorem eHomWhiskerLeft_id_kan (x y : KanCat.{u}) :
    eHomWhiskerLeft SSet.{u} x (𝟙 y) = 𝟙 (x ⟶[SSet.{u}] y) := by
  unfold eHomWhiskerLeft
  rw [eHomEquiv_id]
  exact e_comp_id SSet.{u} x y

private theorem eHomWhiskerLeft_comp_kan (x : KanCat.{u}) {y z w : KanCat.{u}}
    (f : y ⟶ z) (g : z ⟶ w) :
    eHomWhiskerLeft SSet.{u} x (f ≫ g) =
      eHomWhiskerLeft SSet.{u} x f ≫ eHomWhiskerLeft SSet.{u} x g := by
  change ((eHomFunctor SSet.{u} KanCat.{u}).obj (op x)).map (f ≫ g) = _
  rw [Functor.map_comp]
  rfl

private theorem eHomWhiskerLeft_after_eComp_kan (w x y z : KanCat.{u}) (f : y ⟶ z) :
    eComp SSet.{u} w x y ≫ eHomWhiskerLeft SSet.{u} w f =
      ((w ⟶[SSet.{u}] x) ◁ eHomWhiskerLeft SSet.{u} x f) ≫ eComp SSet.{u} w x z := by
  unfold eHomWhiskerLeft
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, ← e_assoc SSet.{u} w x y z]
  have h1 : eComp SSet.{u} w x y ≫ (ρ_ (w ⟶[SSet.{u}] y)).inv =
      (ρ_ ((w ⟶[SSet.{u}] x) ⊗ (x ⟶[SSet.{u}] y))).inv ≫ (eComp SSet.{u} w x y ▷ 𝟙_ SSet.{u}) :=
    (rightUnitor_inv_naturality (eComp SSet.{u} w x y)).symm
  have h2 : (ρ_ ((w ⟶[SSet.{u}] x) ⊗ (x ⟶[SSet.{u}] y))).inv =
      ((w ⟶[SSet.{u}] x) ◁ (ρ_ (x ⟶[SSet.{u}] y)).inv) ≫ (α_ _ _ _).inv := by
    simp
  rw [← Category.assoc (eComp SSet.{u} w x y), h1, h2]
  simp only [Category.assoc]
  congr 1

private theorem eHomWhiskerLeft_eComp_eq_right_kan (w x y z : KanCat.{u}) (f : x ⟶ y) :
    (eHomWhiskerLeft SSet.{u} w f ▷ (y ⟶[SSet.{u}] z)) ≫ eComp SSet.{u} w y z =
      ((w ⟶[SSet.{u}] x) ◁ eHomWhiskerRight SSet.{u} f z) ≫ eComp SSet.{u} w x z := by
  unfold eHomWhiskerLeft eHomWhiskerRight
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  have htri : ((ρ_ (w ⟶[SSet.{u}] x)).inv ▷ (y ⟶[SSet.{u}] z)) ≫
      (α_ (w ⟶[SSet.{u}] x) (𝟙_ SSet.{u}) (y ⟶[SSet.{u}] z)).hom =
      (w ⟶[SSet.{u}] x) ◁ (λ_ (y ⟶[SSet.{u}] z)).inv := by
    rw [← Iso.eq_comp_inv]
    simp
  have hnat : (((w ⟶[SSet.{u}] x) ◁ eHomEquiv SSet.{u} f) ▷ (y ⟶[SSet.{u}] z)) ≫
      (α_ (w ⟶[SSet.{u}] x) (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z)).hom =
      (α_ (w ⟶[SSet.{u}] x) (𝟙_ SSet.{u}) (y ⟶[SSet.{u}] z)).hom ≫
        ((w ⟶[SSet.{u}] x) ◁ (eHomEquiv SSet.{u} f ▷ (y ⟶[SSet.{u}] z))) :=
    associator_naturality_middle (w ⟶[SSet.{u}] x) (eHomEquiv SSet.{u} f) (y ⟶[SSet.{u}] z)
  have hassoc : (eComp SSet.{u} w x y ▷ (y ⟶[SSet.{u}] z)) ≫ eComp SSet.{u} w y z =
      (α_ (w ⟶[SSet.{u}] x) (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z)).hom ≫
        ((w ⟶[SSet.{u}] x) ◁ eComp SSet.{u} x y z) ≫ eComp SSet.{u} w x z := by
    rw [← Iso.inv_comp_eq]
    exact (e_assoc SSet.{u} w x y z).symm
  rw [hassoc, ← Category.assoc _ ((α_ _ _ _).hom), hnat, Category.assoc, ← Category.assoc, htri]

private theorem eId_comp_eHomWhiskerLeft_kan (x y : KanCat.{u}) (f : x ⟶ y) :
    eId SSet.{u} x ≫ eHomWhiskerLeft SSet.{u} x f = eHomEquiv SSet.{u} f := by
  unfold eHomWhiskerLeft
  have h1 : eId SSet.{u} x ≫ (ρ_ (x ⟶[SSet.{u}] x)).inv =
      (ρ_ (𝟙_ SSet.{u})).inv ≫ (eId SSet.{u} x ▷ 𝟙_ SSet.{u}) :=
    (rightUnitor_inv_naturality (eId SSet.{u} x)).symm
  have h2 : (ρ_ (𝟙_ SSet.{u})).inv ≫ (𝟙_ SSet.{u} ◁ eHomEquiv SSet.{u} f) =
      eHomEquiv SSet.{u} f ≫ (λ_ (x ⟶[SSet.{u}] y)).inv := by
    have hunit : (ρ_ (𝟙_ SSet.{u})).inv = (λ_ (𝟙_ SSet.{u})).inv := by
      apply CartesianMonoidalCategory.hom_ext <;> (ext n ⟨⟩; rfl)
    rw [hunit, leftUnitor_inv_naturality]
  rw [← Category.assoc, h1, Category.assoc,
    ← MonoidalCategory.whisker_exchange_assoc, ← Category.assoc, h2, Category.assoc, e_id_comp,
    Category.comp_id]

end EnrichedHelpers

/-- Data of a functor `A × C ⟶ KanCat.{u}` that is `SSet.{u}`-enriched in `A` and ordinary in
`C`. -/
structure BivariateKanData (A : Type (u + 1)) [EnrichedCategory SSet.{u} A]
    (C : Type u) [SmallCategory C] where
  /-- Action on objects. -/
  obj : A → C → KanCat.{u}
  /-- Enriched action in the first variable. -/
  mapA : ∀ {a b : A} (c : C), (a ⟶[SSet.{u}] b) ⟶ (obj a c ⟶[SSet.{u}] obj b c)
  /-- Preservation of identities in the first variable. -/
  mapA_id : ∀ (a : A) (c : C), eId SSet.{u} a ≫ mapA c = eId SSet.{u} (obj a c)
  /-- Preservation of composition in the first variable. -/
  mapA_comp : ∀ (a b d : A) (c : C),
    eComp SSet.{u} a b d ≫ mapA c =
      (mapA c ⊗ₘ mapA c) ≫ eComp SSet.{u} (obj a c) (obj b c) (obj d c)
  /-- Ordinary functoriality in the second variable. -/
  mapC : ∀ (a : A) {c d : C}, (c ⟶ d) → (obj a c ⟶ obj a d)
  /-- Preservation of identities in the second variable. -/
  mapC_id : ∀ (a : A) (c : C), mapC a (𝟙 c) = 𝟙 (obj a c)
  /-- Preservation of composition in the second variable. -/
  mapC_comp : ∀ (a : A) {c d e : C} (f : c ⟶ d) (g : d ⟶ e),
    mapC a (f ≫ g) = mapC a f ≫ mapC a g
  /-- Compatibility between the `A`-enriched action and `C`-functoriality. -/
  nat : ∀ {a b : A} {c d : C} (f : c ⟶ d),
    mapA c ≫ eHomWhiskerLeft SSet.{u} (obj a c) (mapC b f) =
      mapA d ≫ eHomWhiskerRight SSet.{u} (mapC a f) (obj b d)

namespace BivariateKanData

variable {A : Type (u + 1)} [EnrichedCategory SSet.{u} A] {C : Type u} [SmallCategory C]

/-- The strict `C`-diagram in `SSet.{u}` at a fixed object `a : A`. -/
def diagramAt (D : BivariateKanData A C) (a : A) : C ⥤ SSet.{u} where
  obj c := (D.obj a c).obj
  map f := (D.mapC a f).hom
  map_id c := congrArg InducedCategory.Hom.hom (D.mapC_id a c)
  map_comp f g := congrArg InducedCategory.Hom.hom (D.mapC_comp a f g)

theorem diagramAt_kan (D : BivariateKanData A C) (a : A) (c : C) :
    ((D.diagramAt a).obj c).KanComplex :=
  (D.obj a c).property

/-- Pull back a `BivariateKanData` along an enriched functor in the first variable. -/
def precomp {A' : Type (u + 1)} [EnrichedCategory SSet.{u} A']
    (F : EnrichedFunctor SSet.{u} A' A) (D : BivariateKanData A C) :
    BivariateKanData A' C where
  obj a c := D.obj (F.obj a) c
  mapA c := F.map _ _ ≫ D.mapA c
  mapA_id a c := by rw [← Category.assoc, F.map_id, D.mapA_id]
  mapA_comp a b d c := by
    rw [← Category.assoc, F.map_comp, Category.assoc, D.mapA_comp,
      ← MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  mapC a {_ _} f := D.mapC (F.obj a) f
  mapC_id a c := D.mapC_id (F.obj a) c
  mapC_comp a {_ _ _} f g := D.mapC_comp (F.obj a) f g
  nat f := by rw [Category.assoc, D.nat f, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- On an `n`-simplex `(c, s)` of `L(nerve C) ⊗ originalNerve A`, construct the corresponding
`n`-simplex of `spaces.{u} = SimplicialNerve KanCat.{u}`. -/
def simplex (D : BivariateKanData A C) {n : ℕ}
    (c : ComposableArrows C n) (s : (originalNerve.{u, u + 1} A) _⦋n⦌) :
    spaces.{u} _⦋n⦌ where
  obj i := D.obj (ForgetEnrichment.to SSet.{u} (s.obj i)) (c.obj i.as.down)
  map i j :=
    { app := fun d ↦ TypeCat.ofHom fun (p : (i ⟶[SSet.{u}] j).obj d) ↦
        let h : i.as.down ≤ j.as.down := pathDownLE (i := i) (j := j) (p.obj 0)
        ((s.map i j ≫ D.mapA (c.obj i.as.down) ≫
          eHomWhiskerLeft SSet.{u} (D.obj (ForgetEnrichment.to SSet.{u} (s.obj i)) (c.obj i.as.down))
            (D.mapC (ForgetEnrichment.to SSet.{u} (s.obj j)) (c.map (homOfLE h)))).app d) p
      naturality := fun d₁ d₂ θ ↦ by
        apply ConcreteCategory.hom_ext
        intro p
        let h : i.as.down ≤ j.as.down := pathDownLE (i := i) (j := j) (p.obj 0)
        exact ((s.map i j ≫ D.mapA (c.obj i.as.down) ≫
          eHomWhiskerLeft SSet.{u} (D.obj (ForgetEnrichment.to SSet.{u} (s.obj i)) (c.obj i.as.down))
            (D.mapC (ForgetEnrichment.to SSet.{u} (s.obj j)) (c.map (homOfLE h)))).naturality_apply θ p) }
  map_id i := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro _
    have hmap : c.map (homOfLE (le_refl i.as.down)) = 𝟙 (c.obj i.as.down) :=
      (congrArg c.map (Subsingleton.elim _ (𝟙 i.as.down))).trans (c.map_id _)
    have hw : eHomWhiskerLeft SSet.{u} (D.obj (ForgetEnrichment.to SSet.{u} (s.obj i)) (c.obj i.as.down))
        (D.mapC (ForgetEnrichment.to SSet.{u} (s.obj i)) (c.map (homOfLE (le_refl i.as.down)))) =
        𝟙 _ := by
      rw [hmap, D.mapC_id, eHomWhiskerLeft_id_kan]
    have hcomp : eId SSet.{u} i ≫ s.map i i ≫ D.mapA (c.obj i.as.down) ≫
        eHomWhiskerLeft SSet.{u} (D.obj (ForgetEnrichment.to SSet.{u} (s.obj i)) (c.obj i.as.down))
          (D.mapC (ForgetEnrichment.to SSet.{u} (s.obj i)) (c.map (homOfLE (le_refl i.as.down)))) =
        eId SSet.{u} (D.obj (ForgetEnrichment.to SSet.{u} (s.obj i)) (c.obj i.as.down)) := by
      rw [hw]
      change eId SSet.{u} i ≫ s.map i i ≫ (D.mapA (c.obj i.as.down) ≫ 𝟙 _) = _
      rw [Category.comp_id, ← Category.assoc, s.map_id i]
      exact D.mapA_id (ForgetEnrichment.to SSet.{u} (s.obj i)) (c.obj i.as.down)
    exact congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app d PUnit.unit) hcomp
  map_comp i j k := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨p, q⟩
    let hij : i.as.down ≤ j.as.down := pathDownLE (i := i) (j := j) (p.obj 0)
    let hjk : j.as.down ≤ k.as.down := pathDownLE (i := j) (j := k) (q.obj 0)
    let hik : i.as.down ≤ k.as.down := hij.trans hjk
    have hfg : c.map (homOfLE hik) = c.map (homOfLE hij) ≫ c.map (homOfLE hjk) :=
      (congrArg c.map (Subsingleton.elim _ (homOfLE hij ≫ homOfLE hjk))).trans
        (c.map_comp (homOfLE hij) (homOfLE hjk))
    let a := ForgetEnrichment.to SSet.{u} (s.obj i)
    let b := ForgetEnrichment.to SSet.{u} (s.obj j)
    let e := ForgetEnrichment.to SSet.{u} (s.obj k)
    let ci := c.obj i.as.down
    let cj := c.obj j.as.down
    let ck := c.obj k.as.down
    let fij : ci ⟶ cj := c.map (homOfLE hij)
    let fjk : cj ⟶ ck := c.map (homOfLE hjk)
    have hcomp :
        eComp SSet.{u} i j k ≫ s.map i k ≫ D.mapA ci ≫
          eHomWhiskerLeft SSet.{u} (D.obj a ci) (D.mapC e (c.map (homOfLE hik))) =
        ((s.map i j ≫ D.mapA ci ≫ eHomWhiskerLeft SSet.{u} (D.obj a ci) (D.mapC b fij)) ⊗ₘ
         (s.map j k ≫ D.mapA cj ≫ eHomWhiskerLeft SSet.{u} (D.obj b cj) (D.mapC e fjk))) ≫
          eComp SSet.{u} (D.obj a ci) (D.obj b cj) (D.obj e ck) := by
      have hA : eComp SSet.{u} (s.obj i) (s.obj j) (s.obj k) ≫ D.mapA ci =
          (D.mapA ci ⊗ₘ D.mapA ci) ≫ eComp SSet.{u} (D.obj a ci) (D.obj b ci) (D.obj e ci) :=
        D.mapA_comp a b e ci
      have hstep : eComp SSet.{u} i j k ≫ s.map i k ≫ D.mapA ci =
          (s.map i j ⊗ₘ s.map j k) ≫ (D.mapA ci ⊗ₘ D.mapA ci) ≫
            eComp SSet.{u} (D.obj a ci) (D.obj b ci) (D.obj e ci) := by
        rw [← Category.assoc (eComp SSet.{u} i j k), s.map_comp, Category.assoc, hA]
      have hlhs : eComp SSet.{u} i j k ≫ s.map i k ≫ D.mapA ci ≫
          eHomWhiskerLeft SSet.{u} (D.obj a ci) (D.mapC e (c.map (homOfLE hik))) =
          ((s.map i j ⊗ₘ s.map j k) ≫ (D.mapA ci ⊗ₘ D.mapA ci)) ≫
            eComp SSet.{u} (D.obj a ci) (D.obj b ci) (D.obj e ci) ≫
              eHomWhiskerLeft SSet.{u} (D.obj a ci) (D.mapC e fij) ≫
                eHomWhiskerLeft SSet.{u} (D.obj a ci) (D.mapC e fjk) := by
        rw [hfg, D.mapC_comp, eHomWhiskerLeft_comp_kan]
        calc
          eComp SSet.{u} i j k ≫ s.map i k ≫ D.mapA ci ≫
              eHomWhiskerLeft SSet.{u} (D.obj a ci) (D.mapC e fij) ≫
                eHomWhiskerLeft SSet.{u} (D.obj a ci) (D.mapC e fjk)
            = (eComp SSet.{u} i j k ≫ s.map i k ≫ D.mapA ci) ≫
                (eHomWhiskerLeft SSet.{u} (D.obj a ci) (D.mapC e fij) ≫
                  eHomWhiskerLeft SSet.{u} (D.obj a ci) (D.mapC e fjk)) := by
              simp only [Category.assoc]
          _ = ((s.map i j ⊗ₘ s.map j k) ≫ (D.mapA ci ⊗ₘ D.mapA ci)) ≫
                eComp SSet.{u} (D.obj a ci) (D.obj b ci) (D.obj e ci) ≫
                  eHomWhiskerLeft SSet.{u} (D.obj a ci) (D.mapC e fij) ≫
                    eHomWhiskerLeft SSet.{u} (D.obj a ci) (D.mapC e fjk) := by
              rw [hstep]
              simp only [Category.assoc]
      rw [hlhs]
      have h1 := eHomWhiskerLeft_after_eComp_kan (D.obj a ci) (D.obj b ci) (D.obj e ci) (D.obj e cj)
        (D.mapC e fij)
      have h2 := eHomWhiskerLeft_after_eComp_kan (D.obj a ci) (D.obj b ci) (D.obj e cj) (D.obj e ck)
        (D.mapC e fjk)
      have h3 := eHomWhiskerLeft_eComp_eq_right_kan (D.obj a ci) (D.obj b ci) (D.obj b cj)
        (D.obj e ck) (D.mapC b fij)
      simp only [Category.assoc] at h1 h2 h3 ⊢
      rw [← Category.assoc (eComp _ _ _ _), h1, Category.assoc, h2]
      rw [← MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        ← MonoidalCategory.tensorHom_comp_tensorHom_assoc]
      congr 1
      rw [MonoidalCategory.tensorHom_def' (eHomWhiskerLeft SSet.{u} (D.obj a ci) (D.mapC b fij))
          (eHomWhiskerLeft SSet.{u} (D.obj b cj) (D.mapC e fjk)),
        Category.assoc, h3, ← MonoidalCategory.whiskerLeft_comp_assoc]
      rw [MonoidalCategory.tensorHom_def (D.mapA ci) (D.mapA ci),
        MonoidalCategory.tensorHom_def (D.mapA ci) (D.mapA cj),
        Category.assoc, Category.assoc]
      congr 1
      have hmid : D.mapA ci ≫ eHomWhiskerLeft SSet.{u} (D.obj b ci) (D.mapC e fij) ≫
            eHomWhiskerLeft SSet.{u} (D.obj b ci) (D.mapC e fjk) =
          D.mapA cj ≫ eHomWhiskerLeft SSet.{u} (D.obj b cj) (D.mapC e fjk) ≫
            eHomWhiskerRight SSet.{u} (D.mapC b fij) (D.obj e ck) := by
        rw [← Category.assoc, D.nat fij, Category.assoc, eHom_whisker_exchange]
      have hwhisk : ((D.obj a ci ⟶[SSet.{u}] D.obj b ci) ◁ D.mapA ci) ≫
            ((D.obj a ci ⟶[SSet.{u}] D.obj b ci) ◁
              (eHomWhiskerLeft SSet.{u} (D.obj b ci) (D.mapC e fij) ≫
                eHomWhiskerLeft SSet.{u} (D.obj b ci) (D.mapC e fjk))) =
          ((D.obj a ci ⟶[SSet.{u}] D.obj b ci) ◁ D.mapA cj) ≫
            ((D.obj a ci ⟶[SSet.{u}] D.obj b ci) ◁
              (eHomWhiskerLeft SSet.{u} (D.obj b cj) (D.mapC e fjk) ≫
                eHomWhiskerRight SSet.{u} (D.mapC b fij) (D.obj e ck))) := by
        rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, hmid]
      exact congrArg (· ≫ eComp SSet.{u} (D.obj a ci) (D.obj b ci) (D.obj e ck)) hwhisk
    exact congrArg (fun φ : ((i ⟶[SSet.{u}] j) ⊗ (j ⟶[SSet.{u}] k)) ⟶ _ ↦ φ.app d (p, q)) hcomp

set_option backward.isDefEq.respectTransparency false in
/-- Uncurried simplicial map `L(nerve C) ⊗ originalNerve A ⟶ spaces.{u}`. -/
def toSpacesUncurry (D : BivariateKanData A C) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⊗ originalNerve.{u, u + 1} A ⟶ spaces.{u} where
  app n := TypeCat.ofHom fun ⟨c, s⟩ ↦ D.simplex c.down s
  naturality {m n} θ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨c⟩, s⟩
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
    ext d : 2
    ext p
    rfl

/-- Curried simplicial map `originalNerve A ⟶ Fun(L(nerve C), spaces.{u})`. -/
def toFunSpaces (D : BivariateKanData A C) :
    originalNerve.{u, u + 1} A ⟶
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C))).obj spaces.{u} :=
  MonoidalClosed.curry D.toSpacesUncurry

set_option backward.isDefEq.respectTransparency false in
/-- On a vertex `a : A`, `toFunSpaces` evaluates to `strictKanDiagramNerve (D.diagramAt a)`. -/
theorem toFunSpaces_vertex (D : BivariateKanData A C) (a : A) :
    (functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) spaces.{u}).symm
      (D.toFunSpaces.app (op ⦋0⦌)
        ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} A)).symm
          (ForgetEnrichment.of SSet.{u} a))) =
      strictKanDiagramNerve (D.diagramAt a) (D.diagramAt_kan a) := by
  ext ⟨n⟩ ⟨c⟩
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
  ext d : 2
  ext p
  let p : ComposableArrows (SimplicialThickening.Path i.as j.as) d.unop.len := p
  have h : i.as.down ≤ j.as.down := pathDownLE (i := i) (j := j) (p.obj 0)
  change ((eId SSet.{u} a ≫ D.mapA (c.obj i.as.down) ≫
      eHomWhiskerLeft SSet.{u} (D.obj a (c.obj i.as.down))
        (D.mapC a (c.map (homOfLE h)))).app d) PUnit.unit =
    ((ordinaryChainSimplex (c ⋙ strictKanDiagram (D.diagramAt a) (D.diagramAt_kan a))).map i j).app d p
  rw [ordinaryChainSimplex_map _ i j h]
  have hid : eId SSet.{u} a ≫ D.mapA (c.obj i.as.down) ≫
      eHomWhiskerLeft SSet.{u} (D.obj a (c.obj i.as.down))
        (D.mapC a (c.map (homOfLE h))) =
      eHomEquiv SSet.{u} (D.mapC a (c.map (homOfLE h))) := by
    rw [← Category.assoc, D.mapA_id, eId_comp_eHomWhiskerLeft_kan]
  exact congrArg (fun φ : 𝟙_ SSet.{u} ⟶ _ ↦ φ.app d PUnit.unit) hid

/-- `toFunSpaces` commutes with precomposition by an enriched functor in `A`. -/
theorem toFunSpaces_precomp {A' : Type (u + 1)} [EnrichedCategory SSet.{u} A']
    (F : EnrichedFunctor SSet.{u} A' A) (D : BivariateKanData A C) :
    originalNerveMap.{u, u + 1} A' F ≫ D.toFunSpaces = (D.precomp F).toFunSpaces := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, toFunSpaces, toFunSpaces,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  ext ⟨n⟩ ⟨⟨c⟩, s⟩
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
  rfl

end BivariateKanData

end BivariateNerve

/-! ### Section 2: Model transport to `ForgetEnrichment` -/

section ForgetEnrichmentTransport

variable (C : Type (u + 1)) [Category.{u} C] [EnrichedOrdinaryCategory SSet.{u} C]
  [ModelCategory C]

/-- Transport the model classes of an `SSet`-enriched ordinary category to `ForgetEnrichment`. -/
@[implicit_reducible]
def forgetEnrichmentCofibrations : CategoryWithCofibrations (ForgetEnrichment SSet.{u} C) :=
  ⟨(cofibrations C).inverseImage (ForgetEnrichment.equiv SSet.{u} (D := C)).functor⟩

@[implicit_reducible]
def forgetEnrichmentFibrations : CategoryWithFibrations (ForgetEnrichment SSet.{u} C) :=
  ⟨(fibrations C).inverseImage (ForgetEnrichment.equiv SSet.{u} (D := C)).functor⟩

@[implicit_reducible]
def forgetEnrichmentWeakEquivalences :
    CategoryWithWeakEquivalences (ForgetEnrichment SSet.{u} C) :=
  ⟨(weakEquivalences C).inverseImage (ForgetEnrichment.equiv SSet.{u} (D := C)).functor⟩

attribute [local instance] forgetEnrichmentCofibrations forgetEnrichmentFibrations
  forgetEnrichmentWeakEquivalences

/-- The model structure on `ForgetEnrichment SSet.{u} C` transported from `C`. -/
@[implicit_reducible]
def forgetEnrichmentModelCategory : ModelCategory (ForgetEnrichment SSet.{u} C) :=
  ModelCategory.transport (ForgetEnrichment.equiv SSet.{u} (D := C)) rfl rfl rfl

attribute [local instance] forgetEnrichmentModelCategory

theorem isCofibrant_forgetEnrichment_iff (x : C) :
    IsCofibrant (ForgetEnrichment.of SSet.{u} x) ↔ IsCofibrant x := by
  let E := (ForgetEnrichment.equiv SSet.{u} (D := C)).functor
  exact (isCofibrant_iff_of_isInitial (initial.to (ForgetEnrichment.of SSet.{u} x))
      initialIsInitial).trans
    ((Iff.intro (fun h ↦ ⟨h.1⟩) (fun h ↦ ⟨h.1⟩)).trans
      (isCofibrant_iff_of_isInitial (E.map (initial.to (ForgetEnrichment.of SSet.{u} x)))
        (initialIsInitial.isInitialObj E _)).symm)

theorem isFibrant_forgetEnrichment_iff (x : C) :
    IsFibrant (ForgetEnrichment.of SSet.{u} x) ↔ IsFibrant x := by
  let E := (ForgetEnrichment.equiv SSet.{u} (D := C)).functor
  exact (isFibrant_iff_of_isTerminal (terminal.from (ForgetEnrichment.of SSet.{u} x))
      terminalIsTerminal).trans
    ((Iff.intro (fun h ↦ ⟨h.1⟩) (fun h ↦ ⟨h.1⟩)).trans
      (isFibrant_iff_of_isTerminal (E.map (terminal.from (ForgetEnrichment.of SSet.{u} x)))
        (terminalIsTerminal.isTerminalObj E _)).symm)

theorem bifibrant_forgetEnrichment_iff (x : C) :
    letI := forgetEnrichmentModelCategory C
    SplitUniverseQuillen.Bifibrant C x ↔ IsCofibrant x ∧ IsFibrant x :=
  and_congr (isCofibrant_forgetEnrichment_iff C x) (isFibrant_forgetEnrichment_iff C x)

set_option backward.isDefEq.respectTransparency false in
/-- Transport `IsSimplicialModelCategory.{u} C` to `SplitUniverseQuillen.HomAxioms C`. -/
def forgetEnrichmentHomAxioms (hC : IsSimplicialModelCategory.{u} C) :
    SplitUniverseQuillen.HomAxioms.{u, u + 1} C where
  homTerminal a := by
    let T := hC.choose
    let E := (ForgetEnrichment.equiv SSet.{u} (D := C)).functor
    let ht : IsTerminal (E.obj (⊤_ (ForgetEnrichment SSet.{u} C))) :=
      terminalIsTerminal.isTerminalObj E (⊤_ (ForgetEnrichment SSet.{u} C))
    let : ((eHomFunctor SSet.{u} C).obj (op (E.obj a))).IsRightAdjoint :=
      (T.tensorHom.adj (E.obj a)).isRightAdjoint
    exact IsTerminal.isTerminalObj ((eHomFunctor SSet.{u} C).obj (op (E.obj a))) _ ht
  initialHom b := by
    let T := hC.choose
    let E := (ForgetEnrichment.equiv SSet.{u} (D := C)).functor
    let hi : IsInitial (E.obj (⊥_ (ForgetEnrichment SSet.{u} C))) :=
      initialIsInitial.isInitialObj E (⊥_ (ForgetEnrichment SSet.{u} C))
    let e (K : SSet.{u}) : (K ⟶ ((⊥_ (ForgetEnrichment SSet.{u} C)) ⟶[SSet.{u}] b)) ≃
        (E.obj (⊥_ (ForgetEnrichment SSet.{u} C)) ⟶ (T.cotensor.obj (op K)).obj (E.obj b)) :=
      ((T.tensorHom.adj _).homEquiv K (E.obj b)).symm.trans ((T.tensorCotensor.adj K).homEquiv _ _)
    refine IsTerminal.ofUniqueHom (fun K ↦ (e K).symm (hi.to _)) ?_
    intro K f
    apply (e K).injective
    rw [Equiv.apply_symm_apply]
    exact hi.hom_ext _ _
  gap {A B X Y} i p ci fp := by
    let T := hC.choose
    let hT := hC.choose_spec
    let E := (ForgetEnrichment.equiv SSet.{u} (D := C)).functor
    let : Cofibration (E.map i) := ⟨ci.1⟩
    let : Fibration (E.map p) := ⟨fp.1⟩
    let sq := Functor.PullbackObjObj.ofHasPullback (eHomFunctor SSet.{u} C) (E.map i) (E.map p)
    have hwl : ∀ (Z : ForgetEnrichment SSet.{u} C),
        ((eHomFunctor SSet.{u} C).obj (op (E.obj Z))).map (E.map p) =
          eHomWhiskerLeft SSet.{u} Z p := fun Z ↦ by
      change eHomWhiskerLeft SSet.{u} (E.obj Z) (E.map p) = eHomWhiskerLeft SSet.{u} Z p
      unfold eHomWhiskerLeft
      have he : eHomEquiv SSet.{u} (E.map p) = eHomEquiv SSet.{u} p :=
        (eHomEquiv SSet.{u}).apply_symm_apply _
      rw [he]
      rfl
    have hwr : ∀ (Z : ForgetEnrichment SSet.{u} C),
        ((eHomFunctor SSet.{u} C).map (E.map i).op).app (E.obj Z) =
          eHomWhiskerRight SSet.{u} i Z := fun Z ↦ by
      change eHomWhiskerRight SSet.{u} (E.map i) (E.obj Z) = eHomWhiskerRight SSet.{u} i Z
      unfold eHomWhiskerRight
      have he : eHomEquiv SSet.{u} (E.map i) = eHomEquiv SSet.{u} i :=
        (eHomEquiv SSet.{u}).apply_symm_apply _
      rw [he]
      rfl
    have hpb : IsPullback sq.fst sq.snd (eHomWhiskerLeft SSet.{u} A p)
        (eHomWhiskerRight SSet.{u} i Y) := by
      rw [← hwl A, ← hwr Y]
      exact sq.isPullback
    let ePb : sq.pt ≅ pullback (eHomWhiskerLeft SSet.{u} A p) (eHomWhiskerRight SSet.{u} i Y) :=
      hpb.isoPullback
    have hEq : SplitUniverseQuillen.homGap.{u, u + 1} C i p =
        SimplicialTensorCotensor.mappingComparison.{u} (E.map i) (E.map p) ≫ ePb.hom := by
      apply pullback.hom_ext
      · change pullback.lift _ _ _ ≫ pullback.fst _ _ = sq.π ≫ ePb.hom ≫ pullback.fst _ _
        rw [pullback.lift_fst, hpb.isoPullback_hom_fst, sq.π_fst]
        exact (hwr X).symm
      · change pullback.lift _ _ _ ≫ pullback.snd _ _ = sq.π ≫ ePb.hom ≫ pullback.snd _ _
        rw [pullback.lift_snd, hpb.isoPullback_hom_snd, sq.π_snd]
        exact (hwl B).symm
    rw [hEq]
    have hfib : Fibration (SimplicialTensorCotensor.mappingComparison.{u} (E.map i) (E.map p)) := by
      refine (SSet.modelCategoryQuillen.fibration_iff _).2 ?_
      intro K L j hj
      have ho : anodyneExtensions j := by
        rw [anodyneExtensions_eq_llp_rlp]
        exact le_llp_rlp _ _ hj
      have hm : Mono j :=
        ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).1 ho).1
      have hq := hT.2 (E.map i) j inferInstance hm (Or.inr ho)
      let : Cofibration (T.pushoutProduct (E.map i) j) :=
        (HomotopicalAlgebra.cofibration_iff _).2 hq.1
      let : WeakEquivalence (T.pushoutProduct (E.map i) j) := (weakEquivalence_iff _).2 hq.2
      exact (T.hasLiftingProperty_mappingComparison (E.map i) j (E.map p)).1 inferInstance
    refine ⟨inferInstance, fun htriv ↦ ?_⟩
    have hrlp : (monomorphisms SSet.{u}).rlp
        (SimplicialTensorCotensor.mappingComparison.{u} (E.map i) (E.map p)) := by
      intro K L j hj
      let : Mono j := hj
      apply (T.hasLiftingProperty_mappingComparison (E.map i) j (E.map p)).1
      rcases htriv with hi | hp
      · have hq := hT.2 (E.map i) j inferInstance inferInstance (Or.inl ⟨hi.1⟩)
        let : Cofibration (T.pushoutProduct (E.map i) j) :=
          (HomotopicalAlgebra.cofibration_iff _).2 hq.1
        let : WeakEquivalence (T.pushoutProduct (E.map i) j) := (weakEquivalence_iff _).2 hq.2
        infer_instance
      · let : Cofibration (T.pushoutProduct (E.map i) j) := hT.1 (E.map i) j inferInstance inferInstance
        let : WeakEquivalence (E.map p) := ⟨hp.1⟩
        infer_instance
    exact ((monomorphisms SSet.{u}).rlp).comp_mem _ _ hrlp
      (fun _ _ _ _ ↦ inferInstanceAs (HasLiftingProperty _ ePb.hom))

end ForgetEnrichmentTransport

/-! ### Section 3: Bifibrant nerves and the canonical `Sing_X` functors -/

section BifibrantNerves

set_option backward.isDefEq.respectTransparency false

variable (X : TopCat.{u}) (B : Set (Opens X))

/-- Every object of `Over X` is fibrant in the model structure of HTT Proposition 7.1.2.1. -/
theorem isFibrant_spacesOverBaseModelCategory (p : Over X) :
    letI := spacesOverBaseModelCategory X B
    IsFibrant p := by
  let _ := spacesOverBaseModelCategory X B
  let t : Over X := Over.mk (𝟙 X)
  have ht : IsTerminal t := Over.mkIdTerminal
  rw [isFibrant_iff_of_isTerminal (ht.from p) ht, fibration_iff,
    spacesOverBaseModelCategory_fibrations]
  intro U
  have hterm : IsTerminal (relativeSingularSet t U.1) :=
    IsTerminal.ofUniqueHom
      (fun K ↦
        { app := fun n ↦ TypeCat.ofHom fun _ ↦
            ⟨⟨fun z ↦ (z.1 : X), continuous_subtype_val.comp continuous_fst⟩, fun _ ↦ rfl⟩
          naturality := fun _ _ _ ↦ by
            apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; ext _; rfl })
      (fun K f ↦ by
        ext n x
        apply Subtype.ext
        ext z
        exact (f.app n x).property z)
  have hkan : (relativeSingularSet p U.1).KanComplex := relativeSingularSet_kanComplex p U.1
  exact (SSet.modelCategoryQuillen.fibration_iff _).1
    ((isFibrant_iff_of_isTerminal (relativeSingularPostcomp (ht.from p) U.1) hterm).1 hkan)

/-- The coherent nerve `N(Top^\circ_{/X})` of bifibrant objects of `Over X` with respect to the
model structure of HTT Proposition 7.1.2.1 on `B`. -/
@[expose]
def spacesOverBaseBifibrantNerve : SSet.{u + 1} :=
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  letI := spacesOverBaseModelCategory X B
  letI := forgetEnrichmentModelCategory (Over X)
  originalNerve.{u, u + 1} (BifibrantCategory (Over X))

/-- The coherent nerve `N((Pᵒᵖ ⥤ SSet)^\circ_proj)` of bifibrant simplicial presheaves on `P`. -/
@[expose]
def projectivePresheafBifibrantNerve (P : Type u) [Preorder P] : SSet.{u + 1} :=
  letI := simplicialPresheafEnrichedOrdinaryCategory P
  letI := projectiveKanQuillenModelCategory Pᵒᵖ
  letI := forgetEnrichmentModelCategory (Pᵒᵖ ⥤ SSet.{u})
  originalNerve.{u, u + 1} (BifibrantCategory (Pᵒᵖ ⥤ SSet.{u}))

/-- Helper: turn a simplicial map `X ⊗ Δ[n] ⟶ Y` into an `n`-simplex of `(ihom X).obj Y`. -/
private abbrev ihomSimplex {K L : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (f : K ⊗ stdSimplex.obj n.unop ⟶ L) : ((ihom K).obj L).obj n :=
  SSet.yonedaEquiv (MonoidalClosed.curry f)

private theorem ihomSimplex_naturality {K L : SSet.{u}} {m n : SimplexCategoryᵒᵖ}
    (θ : m ⟶ n) (f : K ⊗ stdSimplex.obj m.unop ⟶ L) :
    ((ihom K).obj L).map θ (ihomSimplex f) =
      ihomSimplex ((K ◁ stdSimplex.map θ.unop) ≫ f) := by
  unfold ihomSimplex
  rw [show θ = θ.unop.op from rfl, SSet.yonedaEquiv_naturality, MonoidalClosed.curry_natural_left]
  rfl

private theorem uncurry_yoneda_ihomSimplex {K L : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (f : K ⊗ stdSimplex.obj n.unop ⟶ L) :
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (ihomSimplex f)) = f := by
  unfold ihomSimplex
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]

private theorem ihomSimplex_eq_iff {K L : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (x y : ((ihom K).obj L).obj n) :
    x = y ↔ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x) =
      MonoidalClosed.uncurry (SSet.yonedaEquiv.symm y) :=
  ⟨fun h ↦ by rw [h], fun h ↦ SSet.yonedaEquiv.symm.injective (MonoidalClosed.uncurry_injective h)⟩

private theorem yonedaEquiv_symm_app {A B : SSet.{u}} (φ : A ⟶ B) {n : SimplexCategoryᵒᵖ}
    (x : A.obj n) :
    SSet.yonedaEquiv.symm (φ.app n x) = SSet.yonedaEquiv.symm x ≫ φ := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

private theorem uncurry_yoneda_eId_kan (X : KanCat.{u}) (n : SimplexCategoryᵒᵖ) :
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm ((eId SSet.{u} X).app n PUnit.unit)) =
      CartesianMonoidalCategory.fst X.obj (stdSimplex.obj n.unop) := by
  rcases n with ⟨n⟩
  let φ : 𝟙_ SSet.{u} ⟶ (ihom X.obj).obj X.obj := eId SSet.{u} X
  have h1 : SSet.yonedaEquiv.symm (φ.app (op n) PUnit.unit) =
      SSet.yonedaEquiv.symm (PUnit.unit : (𝟙_ SSet.{u}).obj (op n)) ≫ φ :=
    yonedaEquiv_symm_app φ PUnit.unit
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (φ.app (op n) PUnit.unit)) = _
  rw [h1, MonoidalClosed.uncurry_natural_left]
  ext d ⟨x, t⟩
  rfl

private theorem uncurry_yoneda_eComp_kan (X Y Z : KanCat.{u}) (n : SimplexCategoryᵒᵖ)
    (f : X.obj ⊗ stdSimplex.obj n.unop ⟶ Y.obj) (g : Y.obj ⊗ stdSimplex.obj n.unop ⟶ Z.obj) :
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      ((eComp SSet.{u} X Y Z).app n (ihomSimplex f, ihomSimplex g))) =
      CartesianMonoidalCategory.lift f (CartesianMonoidalCategory.snd X.obj (stdSimplex.obj n.unop)) ≫ g := by
  rcases n with ⟨n⟩
  let φ : (ihom X.obj).obj Y.obj ⊗ (ihom Y.obj).obj Z.obj ⟶ (ihom X.obj).obj Z.obj :=
    eComp SSet.{u} X Y Z
  let p : ((ihom X.obj).obj Y.obj ⊗ (ihom Y.obj).obj Z.obj).obj (op n) :=
    (ihomSimplex f, ihomSimplex g)
  have hpair : SSet.yonedaEquiv.symm p =
      CartesianMonoidalCategory.lift (MonoidalClosed.curry f) (MonoidalClosed.curry g) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, CartesianMonoidalCategory.lift_fst]
      rfl
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, CartesianMonoidalCategory.lift_snd]
      rfl
  have h1 : SSet.yonedaEquiv.symm (φ.app (op n) p) = SSet.yonedaEquiv.symm p ≫ φ :=
    yonedaEquiv_symm_app φ p
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (φ.app (op n) p)) = _
  rw [h1, hpair, MonoidalClosed.uncurry_natural_left]
  ext d ⟨x, t⟩
  have hf := congrFun (congrArg (fun ψ : X.obj ⊗ stdSimplex.obj n ⟶ Y.obj ↦ (ψ.app d : _ → _))
    (MonoidalClosed.uncurry_curry f)) (x, t)
  have hg := congrFun (congrArg (fun ψ : Y.obj ⊗ stdSimplex.obj n ⟶ Z.obj ↦ (ψ.app d : _ → _))
    (MonoidalClosed.uncurry_curry g)) (((MonoidalClosed.uncurry (MonoidalClosed.curry f)).app d) (x, t), t)
  change ((ihom.ev Y.obj).app Z.obj).app d
      (((ihom.ev X.obj).app Y.obj).app d (x, (MonoidalClosed.curry f).app d t),
        (MonoidalClosed.curry g).app d t) =
    g.app d (f.app d (x, t), t)
  exact (congrArg (fun u ↦ ((ihom.ev Y.obj).app Z.obj).app d (u, (MonoidalClosed.curry g).app d t))
    hf).trans (by rw [hf] at hg; exact hg)

private theorem uncurry_yoneda_eHomWhiskerLeft_kan (X Y Z : KanCat.{u}) (h : Y ⟶ Z)
    (n : SimplexCategoryᵒᵖ) (f : X.obj ⊗ stdSimplex.obj n.unop ⟶ Y.obj) :
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      ((eHomWhiskerLeft SSet.{u} X h).app n (ihomSimplex f))) = f ≫ h.hom := by
  rcases n with ⟨n⟩
  have hw : eHomWhiskerLeft SSet.{u} X h = (ihom X.obj).map h.hom := by
    apply MonoidalClosed.uncurry_injective
    ext d ⟨x, a⟩
    rfl
  have h1 : SSet.yonedaEquiv.symm (((ihom X.obj).map h.hom).app (op n) (ihomSimplex f)) =
      SSet.yonedaEquiv.symm (ihomSimplex f) ≫ (ihom X.obj).map h.hom :=
    yonedaEquiv_symm_app ((ihom X.obj).map h.hom) (ihomSimplex f)
  let φ : (ihom X.obj).obj Y.obj ⟶ (ihom X.obj).obj Z.obj := eHomWhiskerLeft SSet.{u} X h
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (φ.app (op n) (ihomSimplex f))) = _
  have hφ : φ = (ihom X.obj).map h.hom := hw
  rw [hφ, h1]
  unfold ihomSimplex
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]

private theorem uncurry_yoneda_eHomWhiskerRight_kan (X Y Z : KanCat.{u}) (h : X ⟶ Y)
    (n : SimplexCategoryᵒᵖ) (g : Y.obj ⊗ stdSimplex.obj n.unop ⟶ Z.obj) :
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      ((eHomWhiskerRight SSet.{u} h Z).app n (ihomSimplex g))) = (h.hom ▷ stdSimplex.obj n.unop) ≫ g := by
  rcases n with ⟨n⟩
  have hw : eHomWhiskerRight SSet.{u} h Z = (MonoidalClosed.pre h.hom).app Z.obj := by
    apply MonoidalClosed.uncurry_injective
    ext d ⟨x, a⟩
    rfl
  have h1 : SSet.yonedaEquiv.symm (((MonoidalClosed.pre h.hom).app Z.obj).app (op n) (ihomSimplex g)) =
      SSet.yonedaEquiv.symm (ihomSimplex g) ≫ (MonoidalClosed.pre h.hom).app Z.obj :=
    yonedaEquiv_symm_app ((MonoidalClosed.pre h.hom).app Z.obj) (ihomSimplex g)
  let φ : (ihom Y.obj).obj Z.obj ⟶ (ihom X.obj).obj Z.obj := eHomWhiskerRight SSet.{u} h Z
  change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (φ.app (op n) (ihomSimplex g))) = _
  have hφ : φ = (MonoidalClosed.pre h.hom).app Z.obj := hw
  rw [hφ, h1]
  unfold ihomSimplex
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]

/-- Bivariate Kan-complex data `(F, V) ↦ F(V)` for bifibrant simplicial presheaves on `P`. -/
def projectivePresheafBivariateData (P : Type u) [Preorder P] :
    letI := simplicialPresheafEnrichedOrdinaryCategory P
    letI := projectiveKanQuillenModelCategory Pᵒᵖ
    letI := forgetEnrichmentModelCategory (Pᵒᵖ ⥤ SSet.{u})
    BivariateKanData (BifibrantCategory (Pᵒᵖ ⥤ SSet.{u})) Pᵒᵖ :=
  letI := simplicialPresheafEnrichedOrdinaryCategory P
  letI := projectiveKanQuillenModelCategory Pᵒᵖ
  letI := forgetEnrichmentModelCategory (Pᵒᵖ ⥤ SSet.{u})
  let objKan : BifibrantCategory (Pᵒᵖ ⥤ SSet.{u}) → Pᵒᵖ → KanCat.{u} := fun F V ↦
    ⟨F.val.obj V, by
      let := kanQuillenModelCategory.{u}
      have hfib : IsFibrant F.val := (isFibrant_forgetEnrichment_iff _ F.val).1 F.property.2
      have h : projectiveFibrations Pᵒᵖ SSet.{u} (terminal.from F.val) :=
        (projectiveKanQuillenModelCategory_fibrations Pᵒᵖ) ▸
          (fibration_iff _).1 (inferInstance : Fibration (terminal.from F.val))
      let : Fibration ((terminal.from F.val).app V) := (projectiveFibrations_iff _).1 h V
      let e := (evaluation Pᵒᵖ SSet.{u}).obj V
      have ht := terminalIsTerminal.isTerminalObj e (⊤_ (Pᵒᵖ ⥤ SSet.{u}))
      exact (isFibrant_iff_of_isTerminal ((terminal.from F.val).app V) ht).2 inferInstance⟩
  { obj := objKan
    mapA := fun {F G} V ↦
      { app := fun n ↦ TypeCat.ofHom fun α ↦ ihomSimplex (α.app V)
        naturality := fun {m n} θ ↦ by
          apply ConcreteCategory.hom_ext; intro α
          exact (ihomSimplex_naturality θ (α.app V)).symm }
    mapA_id := fun F V ↦ by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨⟩
      apply (ihomSimplex_eq_iff _ _).2
      change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          (ihomSimplex (CartesianMonoidalCategory.fst (F.val.obj V) (stdSimplex.obj n.unop)))) = _
      rw [uncurry_yoneda_ihomSimplex, uncurry_yoneda_eId_kan (objKan F V)]
    mapA_comp := fun F G H V ↦ by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
      apply (ihomSimplex_eq_iff _ _).2
      change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          (ihomSimplex (CartesianMonoidalCategory.lift (α.app V)
            (CartesianMonoidalCategory.snd (F.val.obj V) (stdSimplex.obj n.unop)) ≫ β.app V))) =
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          ((eComp SSet.{u} (objKan F V) (objKan G V) (objKan H V)).app n
            (ihomSimplex (α.app V), ihomSimplex (β.app V))))
      rw [uncurry_yoneda_ihomSimplex, uncurry_yoneda_eComp_kan]
    mapC := fun F {_ _} f ↦ ObjectProperty.homMk (F.val.map f)
    mapC_id := fun F V ↦ InducedCategory.hom_ext (F.val.map_id V)
    mapC_comp := fun F {_ _ _} f g ↦ InducedCategory.hom_ext (F.val.map_comp f g)
    nat := fun {F G} {V W} f ↦ by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro α
      apply (ihomSimplex_eq_iff _ _).2
      change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          ((eHomWhiskerLeft SSet.{u} (objKan F V)
            (ObjectProperty.homMk (G.val.map f) : objKan G V ⟶ objKan G W)).app n
            (ihomSimplex (α.app V)))) =
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          ((eHomWhiskerRight SSet.{u}
            (ObjectProperty.homMk (F.val.map f) : objKan F V ⟶ objKan F W) (objKan G W)).app n
            (ihomSimplex (α.app W))))
      rw [uncurry_yoneda_eHomWhiskerLeft_kan, uncurry_yoneda_eHomWhiskerRight_kan]
      exact (α.naturality f).symm }

/-- The canonical rectification comparison
`Ψ_P : N((Pᵒᵖ ⥤ SSet)^\circ_proj) ⟶ Fun(L(N(Pᵒᵖ)), spaces.{u})`. -/
@[expose]
def strictPresheafNerveComparison (P : Type u) [Preorder P] :
    projectivePresheafBifibrantNerve P ⟶
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Pᵒᵖ))).obj spaces.{u} :=
  letI := simplicialPresheafEnrichedOrdinaryCategory P
  letI := projectiveKanQuillenModelCategory Pᵒᵖ
  letI := forgetEnrichmentModelCategory (Pᵒᵖ ⥤ SSet.{u})
  (projectivePresheafBivariateData P).toFunSpaces

/-- Bivariate Kan-complex data `(p, V) ↦ Sing_X(p, V)` for bifibrant spaces over `X`. -/
def relativeSingularBivariateData :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := spacesOverBaseModelCategory X B
    letI := forgetEnrichmentModelCategory (Over X)
    BivariateKanData (BifibrantCategory (Over X)) Bᵒᵖ :=
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  letI := spacesOverBaseModelCategory X B
  letI := forgetEnrichmentModelCategory (Over X)
  let objKan : BifibrantCategory (Over X) → Bᵒᵖ → KanCat.{u} := fun p V ↦
    ⟨relativeSingularSet p.val V.unop.1, relativeSingularSet_kanComplex p.val V.unop.1⟩
  { obj := objKan
    mapA := fun {p q} V ↦
      relativeSingularEnrichedMap (B := B) p.val q.val ≫
        { app := fun n ↦ TypeCat.ofHom fun α ↦ ihomSimplex (α.app V)
          naturality := fun {m n} θ ↦ by
            apply ConcreteCategory.hom_ext; intro α
            exact (ihomSimplex_naturality θ (α.app V)).symm }
    mapA_id := fun p V ↦ by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨⟩
      apply (ihomSimplex_eq_iff _ _).2
      change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          (ihomSimplex (((relativeSingularEnrichedMap (B := B) p.val p.val).app n
            ((eId SSet.{u} p).app n PUnit.unit)).app V))) = _
      rw [uncurry_yoneda_ihomSimplex, uncurry_yoneda_eId_kan (objKan p V)]
      ext k ⟨x, t⟩; apply Subtype.ext; ext z; rfl
    mapA_comp := fun p q r V ↦ by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
      apply (ihomSimplex_eq_iff _ _).2
      change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          (ihomSimplex (((relativeSingularEnrichedMap (B := B) p.val r.val).app n
            ((eComp SSet.{u} p q r).app n (α, β))).app V))) =
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          ((eComp SSet.{u} (objKan p V) (objKan q V) (objKan r V)).app n
            (ihomSimplex (((relativeSingularEnrichedMap (B := B) p.val q.val).app n α).app V),
             ihomSimplex (((relativeSingularEnrichedMap (B := B) q.val r.val).app n β).app V))))
      rw [uncurry_yoneda_ihomSimplex, uncurry_yoneda_eComp_kan]
      ext k ⟨x, t⟩; apply Subtype.ext; ext z; rfl
    mapC := fun p {_ _} f ↦
      ObjectProperty.homMk (relativeSingularRestrict p.val (homOfLE (leOfHom f.unop)))
    mapC_id := fun p V ↦ by
      apply InducedCategory.hom_ext; ext n s; apply Subtype.ext; ext z; rfl
    mapC_comp := fun p {_ _ _} f g ↦ by
      apply InducedCategory.hom_ext; ext n s; apply Subtype.ext; ext z; rfl
    nat := fun {p q} {V W} f ↦ by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro α
      apply (ihomSimplex_eq_iff _ _).2
      change MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          ((eHomWhiskerLeft SSet.{u} (objKan p V)
            (ObjectProperty.homMk (relativeSingularRestrict q.val (homOfLE (leOfHom f.unop))) :
              objKan q V ⟶ objKan q W)).app n
            (ihomSimplex (((relativeSingularEnrichedMap (B := B) p.val q.val).app n α).app V)))) =
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
          ((eHomWhiskerRight SSet.{u}
            (ObjectProperty.homMk (relativeSingularRestrict p.val (homOfLE (leOfHom f.unop))) :
              objKan p V ⟶ objKan p W)
            (objKan q W)).app n
            (ihomSimplex (((relativeSingularEnrichedMap (B := B) p.val q.val).app n α).app W))))
      rw [uncurry_yoneda_eHomWhiskerLeft_kan, uncurry_yoneda_eHomWhiskerRight_kan]
      ext k ⟨x, t⟩; apply Subtype.ext; ext z; rfl }

/-- The raw `Sing_X` functor `N(Top^\circ_{/X}) ⟶ Fun(L(N(Bᵒᵖ)), spaces.{u})`. -/
@[expose]
def singPresheafFunctor :
    spacesOverBaseBifibrantNerve X B ⟶
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Bᵒᵖ))).obj spaces.{u} :=
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  letI := spacesOverBaseModelCategory X B
  letI := forgetEnrichmentModelCategory (Over X)
  (relativeSingularBivariateData X B).toFunSpaces

/-- Reindexing along `liftedParacompactOpensIso X` transports `Fun(L(N(Bᵒᵖ)), spaces)` to
`Fun(N((liftedParacompactOpens X)ᵒᵖ), spaces)`. -/
abbrev paracompactNerveReindex :
    (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (paracompactOpens X)ᵒᵖ))).obj spaces.{u} ⟶
      (ihom (nerve (liftedParacompactOpens X)ᵒᵖ)).obj spaces.{u} :=
  (pre (nerveOpLiftIso (liftedParacompactOpensIso X)).hom).app spaces.{u}

/-- The canonical functor `N(Top^\circ_{/X}) ⟶ Shv(B)` on the open `Fσ` basis of a paracompact
Hausdorff space `X`, induced by `Sing_X` and HTT Proposition 7.1.3.14. -/
@[expose]
def singBasisFunctor [T2Space X] [ParacompactSpace X] :
    spacesOverBaseBifibrantNerve X (paracompactOpens X) ⟶
      (paracompactBasisSheaves X : SSet.{u + 1}) :=
  Subcomplex.lift (singPresheafFunctor X (paracompactOpens X) ≫ paracompactNerveReindex X) (by
    let := spacesOverBaseEnrichedOrdinaryCategory X
    let := spacesOverBaseModelCategory X (paracompactOpens X)
    let := forgetEnrichmentModelCategory (Over X)
    rintro ⟨n⟩ _ ⟨x, rfl⟩
    rw [paracompactBasisSheaves, basisSheaves, mem_fullSubcategory_obj]
    intro v
    have hnat :=
      (singPresheafFunctor X (paracompactOpens X) ≫ paracompactNerveReindex X).naturality_apply
        v.op x
    set x0 := (spacesOverBaseBifibrantNerve X (paracompactOpens X)).map v.op x
    obtain ⟨p, hp⟩ := (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
      (BifibrantCategory (Over X)))).symm.surjective x0
    change IsBasisSheaf (liftedParacompactOpens X)
      ((functionSpaceVertexEquiv (nerve (liftedParacompactOpens X)ᵒᵖ) spaces.{u}).symm
        (((ihom (nerve (liftedParacompactOpens X)ᵒᵖ)).obj spaces.{u}).map v.op
          ((singPresheafFunctor X (paracompactOpens X) ≫ paracompactNerveReindex X).app (op n) x)))
    rw [← hnat, ← hp]
    have hv := (relativeSingularBivariateData X (paracompactOpens X)).toFunSpaces_vertex
      (ForgetEnrichment.to SSet.{u} p)
    have hpre : (functionSpaceVertexEquiv (nerve (liftedParacompactOpens X)ᵒᵖ) spaces.{u}).symm
        ((paracompactNerveReindex X).app (op ⦋0⦌)
          ((singPresheafFunctor X (paracompactOpens X)).app (op ⦋0⦌)
            ((simplicialNerveVertexEquiv _).symm p))) =
        (nerveOpLiftIso (liftedParacompactOpensIso X)).hom ≫
          strictKanDiagramNerve
            ((relativeSingularBivariateData X (paracompactOpens X)).diagramAt
              (ForgetEnrichment.to SSet.{u} p))
            ((relativeSingularBivariateData X (paracompactOpens X)).diagramAt_kan
              (ForgetEnrichment.to SSet.{u} p)) := by
      have h1 : (singPresheafFunctor X (paracompactOpens X)).app (op ⦋0⦌)
          ((simplicialNerveVertexEquiv _).symm p) =
          functionSpaceVertexEquiv _ spaces.{u}
            (strictKanDiagramNerve
              ((relativeSingularBivariateData X (paracompactOpens X)).diagramAt
                (ForgetEnrichment.to SSet.{u} p))
              ((relativeSingularBivariateData X (paracompactOpens X)).diagramAt_kan
                (ForgetEnrichment.to SSet.{u} p))) := by
        apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
        rw [Equiv.symm_apply_apply]
        exact hv
      rw [h1, paracompactNerveReindex, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
    change IsBasisSheaf (liftedParacompactOpens X)
      ((functionSpaceVertexEquiv (nerve (liftedParacompactOpens X)ᵒᵖ) spaces.{u}).symm
        ((paracompactNerveReindex X).app (op ⦋0⦌)
          ((singPresheafFunctor X (paracompactOpens X)).app (op ⦋0⦌)
            ((simplicialNerveVertexEquiv _).symm p))))
    rw [hpre]
    exact isBasisSheaf_relativeSingularBasisDiagram (ForgetEnrichment.to SSet.{u} p).val)

@[reassoc]
theorem singBasisFunctor_ι [T2Space X] [ParacompactSpace X] :
    singBasisFunctor X ≫ (paracompactBasisSheaves X).ι =
      singPresheafFunctor X (paracompactOpens X) ≫ paracompactNerveReindex X :=
  rfl

/-- Evaluating `singBasisFunctor X` on a bifibrant space `p` over `X` at a basis open
`U ∈ paracompactOpens X` recovers the Kan complex `relativeSingularSet p.val U.1`. -/
theorem singBasisFunctor_vertex_eval [T2Space X] [ParacompactSpace X]
    (U : paracompactOpens X) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    letI := forgetEnrichmentModelCategory (Over X)
    ∀ p : BifibrantCategory (Over X),
      (spaces.vertexEquiv
        (((functionSpaceVertexEquiv (nerve (liftedParacompactOpens X)ᵒᵖ) spaces.{u}).symm
          ((singBasisFunctor X).app (op ⦋0⦌)
            ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
              (BifibrantCategory (Over X)))).symm (ForgetEnrichment.of SSet.{u} p))).1).app
          (op ⦋0⦌) (nerveEquiv.symm (op ((liftedParacompactOpensIso X).symm U))))).obj =
        relativeSingularSet p.val U.1 := by
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := spacesOverBaseModelCategory X (paracompactOpens X)
  let := forgetEnrichmentModelCategory (Over X)
  intro p
  have hι : ((singBasisFunctor X).app (op ⦋0⦌)
      ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
        (BifibrantCategory (Over X)))).symm (ForgetEnrichment.of SSet.{u} p))).1 =
      (paracompactNerveReindex X).app (op ⦋0⦌)
        ((singPresheafFunctor X (paracompactOpens X)).app (op ⦋0⦌)
          ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
            (BifibrantCategory (Over X)))).symm (ForgetEnrichment.of SSet.{u} p))) :=
    congrFun (congrArg (fun φ : spacesOverBaseBifibrantNerve X (paracompactOpens X) ⟶ _ ↦
      (φ.app (op ⦋0⦌) : _ → _)) (singBasisFunctor_ι X)) _
  rw [hι]
  have hv := (relativeSingularBivariateData X (paracompactOpens X)).toFunSpaces_vertex p
  have h1 : (singPresheafFunctor X (paracompactOpens X)).app (op ⦋0⦌)
      ((simplicialNerveVertexEquiv _).symm (ForgetEnrichment.of SSet.{u} p)) =
      functionSpaceVertexEquiv _ spaces.{u}
        (strictKanDiagramNerve
          ((relativeSingularBivariateData X (paracompactOpens X)).diagramAt p)
          ((relativeSingularBivariateData X (paracompactOpens X)).diagramAt_kan p)) := by
    apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
    rw [Equiv.symm_apply_apply]
    exact hv
  rw [h1, paracompactNerveReindex, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
  have hobj : ((nerveOpLiftIso (liftedParacompactOpensIso X)).hom ≫
      strictKanDiagramNerve
        ((relativeSingularBivariateData X (paracompactOpens X)).diagramAt p)
        ((relativeSingularBivariateData X (paracompactOpens X)).diagramAt_kan p)).app
      (op ⦋0⦌) (nerveEquiv.symm (op ((liftedParacompactOpensIso X).symm U))) =
      spaces.ofKan ⟨relativeSingularSet p.val U.1, relativeSingularSet_kanComplex p.val U.1⟩ := by
    have hmap : (nerveOpLiftIso (liftedParacompactOpensIso X)).hom.app (op ⦋0⦌)
        (nerveEquiv.symm (op ((liftedParacompactOpensIso X).symm U))) =
        ULift.up.{u + 1} (nerveEquiv.symm (op U)) := by
      apply congrArg ULift.up
      apply nerveEquiv.injective
      rw [Equiv.apply_symm_apply]
      change op ((liftedParacompactOpensIso X) ((liftedParacompactOpensIso X).symm U)) = op U
      rw [OrderIso.apply_symm_apply]
    change (strictKanDiagramNerve _ _).app (op ⦋0⦌)
      ((nerveOpLiftIso (liftedParacompactOpensIso X)).hom.app (op ⦋0⦌)
        (nerveEquiv.symm (op ((liftedParacompactOpensIso X).symm U)))) = _
    rw [hmap]
    exact (congrArg (fun z ↦ (strictKanDiagramNerve _ _).app (op ⦋0⦌) (ULift.up z))
      (ComposableArrows.ext₀ rfl)).trans (strictKanDiagramNerve_vertex _ _ (op U))
  rw [hobj]
  exact congrArg ObjectProperty.FullSubcategory.obj (spaces.vertexEquiv_ofKan _)

/-- **HTT Corollary 7.1.4.4 functor**: the canonical functor of `∞`-categories
`N(Top^\circ_{/X}) ⟶ Shv(X)` induced by `Sing_X` and right Kan extension from the open `Fσ`
basis. -/
@[expose]
def singSheafFunctor [T2Space X] [ParacompactSpace X] :
    spacesOverBaseBifibrantNerve X (paracompactOpens X) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) :=
  singBasisFunctor X ≫ paracompactBasisSheafExtension X

@[reassoc (attr := simp)]
theorem singSheafFunctor_comp_restriction [T2Space X] [ParacompactSpace X] :
    singSheafFunctor X ≫ paracompactSheafBasisRestriction X = singBasisFunctor X := by
  rw [singSheafFunctor, Category.assoc, paracompactBasisSheafExtension_comp_restriction,
    Category.comp_id]

end BifibrantNerves

end

end HigherToposTheory
