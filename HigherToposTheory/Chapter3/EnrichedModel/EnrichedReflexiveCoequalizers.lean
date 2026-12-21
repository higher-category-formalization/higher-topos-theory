module

public import HigherToposTheory.Chapter3.EnrichedModel.ReflexiveTensor
public import Mathlib.CategoryTheory.Enriched.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HigherToposTheory.EnrichedModel.EnrichedReflexiveCoequalizers

noncomputable section
universe w u a b

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {X : Type a}

abbrev Enrichment (X : Type a) := EnrichedCategory V X

/-- Enriched hom maps above a specified function of objects. -/
structure Over {Y : Type b} (P : Enrichment (V := V) X) (Q : Enrichment (V := V) Y)
    (k : X → Y) where
  map : ∀ x y, P.Hom x y ⟶ Q.Hom (k x) (k y)
  id : ∀ x, P.id x ≫ map x x = Q.id (k x)
  comp : ∀ x y z, P.comp x y z ≫ map x z =
    (map x y ⊗ₘ map y z) ≫ Q.comp (k x) (k y) (k z)

attribute [reassoc] Over.comp

variable [HasCoequalizers V]
  [∀ Z : V, PreservesColimitsOfShape WalkingParallelPair (tensorLeft Z)]
  [∀ Z : V, PreservesColimitsOfShape WalkingParallelPair (tensorRight Z)]
  {P B : Enrichment (V := V) X} (f g : Over P B id) (s : Over B P id)
  (sf : ∀ x y, s.map x y ≫ f.map x y = 𝟙 _)
  (sg : ∀ x y, s.map x y ≫ g.map x y = 𝟙 _)

abbrev hom (x y : X) := coequalizer (f.map x y) (g.map x y)
abbrev π (x y : X) : B.Hom x y ⟶ hom f g x y := coequalizer.π _ _
abbrev qcol (x y : X) := coequalizerIsCoequalizer (f.map x y) (g.map x y)

def tensorCofork {x y z : X} :
    IsColimit (Cofork.ofπ (π f g x y ⊗ₘ π f g y z) (by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        coequalizer.condition, coequalizer.condition]) :
      Cofork (f.map x y ⊗ₘ f.map y z) (g.map x y ⊗ₘ g.map y z)) :=
  tensorReflexiveCoequalizer (s.map x y) (s.map y z) (sf x y) (sg x y)
    (sf y z) (sg y z) (qcol f g x y) (qcol f g y z)

def tripleCofork {x y z t : X} :
    IsColimit (Cofork.ofπ (π f g x y ⊗ₘ (π f g y z ⊗ₘ π f g z t)) (by
      simp only [tensorHom_comp_tensorHom]
      rw [coequalizer.condition (f.map x y) (g.map x y),
        coequalizer.condition (f.map y z) (g.map y z),
        coequalizer.condition (f.map z t) (g.map z t)]) :
      Cofork (f.map x y ⊗ₘ (f.map y z ⊗ₘ f.map z t))
        (g.map x y ⊗ₘ (g.map y z ⊗ₘ g.map z t))) :=
  tensorReflexiveCoequalizer (s.map x y) (s.map y z ⊗ₘ s.map z t) (sf x y) (sg x y)
    (by rw [tensorHom_comp_tensorHom, sf, sf, id_tensorHom_id])
    (by rw [tensorHom_comp_tensorHom, sg, sg, id_tensorHom_id])
    (qcol f g x y) (tensorCofork f g s sf sg)

def unit (x : X) : 𝟙_ V ⟶ hom f g x x := B.id x ≫ π f g x x

include s sf sg in
def mul (x y z : X) : hom f g x y ⊗ hom f g y z ⟶ hom f g x z :=
  (tensorCofork f g s sf sg).desc (Cofork.ofπ (B.comp x y z ≫ π f g x z) (by
    erw [← f.comp_assoc x y z, ← g.comp_assoc x y z, coequalizer.condition]))

include s sf sg in
@[reassoc] theorem π_mul (x y z : X) :
    (π f g x y ⊗ₘ π f g y z) ≫ mul f g s sf sg x y z =
    B.comp x y z ≫ π f g x z :=
  Cofork.IsColimit.π_desc (tensorCofork f g s sf sg)

set_option backward.isDefEq.respectTransparency false in
@[instance_reducible] def quotient : Enrichment (V := V) X where
  Hom := hom f g
  id := unit f g
  comp := mul f g s sf sg
  id_comp x y := by
    apply Cofork.IsColimit.hom_ext (qcol f g x y)
    change π f g x y ≫ _ = π f g x y ≫ _
    rw [Category.comp_id, leftUnitor_inv_naturality_assoc, unit]
    have h : (𝟙_ V ◁ π f g x y) ≫ (B.id x ≫ π f g x x) ▷ hom f g x y =
        (B.id x ▷ B.Hom x y) ≫ (π f g x x ⊗ₘ π f g x y) := by
      simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    rw [reassoc_of% h, π_mul, reassoc_of% (B.id_comp x y)]
  comp_id x y := by
    apply Cofork.IsColimit.hom_ext (qcol f g x y)
    change π f g x y ≫ _ = π f g x y ≫ _
    rw [Category.comp_id, rightUnitor_inv_naturality_assoc, unit]
    have h : (π f g x y ▷ 𝟙_ V) ≫ hom f g x y ◁ (B.id y ≫ π f g y y) =
        (B.Hom x y ◁ B.id y) ≫ (π f g x y ⊗ₘ π f g y y) := by
      simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
        Category.id_comp, Category.comp_id]
    rw [reassoc_of% h, π_mul, reassoc_of% (B.comp_id x y)]
  assoc v x y z := by
    apply Cofork.IsColimit.hom_ext (tripleCofork f g s sf sg)
    let p := π f g v x
    let q := π f g x y
    let r := π f g y z
    let pq := π f g v y
    let qr := π f g x z
    change (p ⊗ₘ (q ⊗ₘ r)) ≫ _ = (p ⊗ₘ (q ⊗ₘ r)) ≫ _
    have hL : (B.comp v x y ≫ pq) ⊗ₘ r =
        (B.comp v x y ▷ B.Hom y z) ≫ (pq ⊗ₘ r) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
    have hR : p ⊗ₘ (B.comp x y z ≫ qr) =
        (B.Hom v x ◁ B.comp x y z) ≫ (p ⊗ₘ qr) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
    erw [associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc,
      π_mul f g s sf sg v x y, tensorHom_comp_whiskerLeft_assoc, π_mul f g s sf sg x y z,
      hL, hR, Category.assoc, Category.assoc, π_mul f g s sf sg v y z, π_mul f g s sf sg v x z]
    simp only [← Category.assoc, B.assoc]

def leg : Over B (quotient f g s sf sg) id where
  map := π f g
  id _ := rfl
  comp x y z := (π_mul f g s sf sg x y z).symm

variable {Y : Type b} {E : Enrichment (V := V) Y} {k : X → Y}

def desc (h : Over B E k) (hh : ∀ x y, f.map x y ≫ h.map x y = g.map x y ≫ h.map x y) :
    Over (quotient f g s sf sg) E k where
  map x y := coequalizer.desc (h.map x y) (hh x y)
  id x := by
    change (B.id x ≫ π f g x x) ≫ coequalizer.desc (h.map x x) (hh x x) = _
    rw [Category.assoc, coequalizer.π_desc, h.id]
  comp x y z := by
    apply Cofork.IsColimit.hom_ext (tensorCofork f g s sf sg)
    change (π f g x y ⊗ₘ π f g y z) ≫
        mul f g s sf sg x y z ≫ coequalizer.desc (h.map x z) (hh x z) =
      (π f g x y ⊗ₘ π f g y z) ≫
        (coequalizer.desc (h.map x y) (hh x y) ⊗ₘ coequalizer.desc (h.map y z) (hh y z)) ≫
        E.comp (k x) (k y) (k z)
    rw [π_mul_assoc f g s sf sg x y z, coequalizer.π_desc, ← Category.assoc, tensorHom_comp_tensorHom,
      coequalizer.π_desc, coequalizer.π_desc, h.comp]

@[reassoc] theorem π_desc (h : Over B E k)
    (hh : ∀ x y, f.map x y ≫ h.map x y = g.map x y ≫ h.map x y) (x y : X) :
    π f g x y ≫ (desc f g s sf sg h hh).map x y = h.map x y :=
  coequalizer.π_desc _ _

theorem desc_unique (h : Over B E k)
    (hh : ∀ x y, f.map x y ≫ h.map x y = g.map x y ≫ h.map x y)
    (m : Over (quotient f g s sf sg) E k)
    (hm : ∀ x y, π f g x y ≫ m.map x y = h.map x y) :
    m = desc f g s sf sg h hh := by
  cases m
  congr
  funext x y
  apply Cofork.IsColimit.hom_ext (qcol f g x y)
  exact (hm x y).trans (π_desc f g s sf sg h hh x y).symm

end

end HigherToposTheory.EnrichedModel.EnrichedReflexiveCoequalizers
