module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedHomTransport
public import HigherToposTheory.Chapter3.EnrichedModel.LocalizationReflection
public import HigherToposTheory.Chapter3.EnrichedModel.FilteredEnrichedWeakEquivalences

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section
universe w u a b
attribute [local instance] enrichedCategory

set_option backward.isDefEq.respectTransparency false in
def underlyingFullyFaithful {M : Type u} [Category.{w} M] [MonoidalCategory M]
    {C : Type a} [EnrichedCategory M C] {D : Type b} [EnrichedCategory M D]
    (G : EnrichedFunctor M C D) (h : ∀ x y, IsIso (G.map x y)) : G.forget.FullyFaithful where
  preimage {x y} f := ForgetEnrichment.homOf M (ForgetEnrichment.homTo M f ≫ inv (G.map x y))
  map_preimage {x y} f := by
    change ForgetEnrichment.homOf M
      ((ForgetEnrichment.homTo M f ≫ inv (G.map x y)) ≫ G.map x y) = f
    erw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rfl
  preimage_map {x y} f := by
    change ForgetEnrichment.homOf M
      ((ForgetEnrichment.homTo M f ≫ G.map x y) ≫ inv (G.map x y)) = f
    erw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rfl

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  [ModelCategory V] [(weakEquivalences V).IsMonoidal]
  {C D E : EnrichedCat.{w,u,w} V} (f : C ⟶ D) (g : D ⟶ E)

set_option backward.isDefEq.respectTransparency false in
theorem enrichedWeakEquivalence_cancel_g
    (hg : enrichedWeakEquivalences V g) (hfg : enrichedWeakEquivalences V (f ≫ g)) :
    enrichedWeakEquivalences V f := by
  refine ⟨fun x y => ?_, ⟨fun y => ?_⟩⟩
  · have := hg.1 (f.obj x) (f.obj y)
    have : WeakEquivalence (f.map x y ≫ g.map (f.obj x) (f.obj y)) := hfg.1 x y
    exact weakEquivalence_of_postcomp (f.map x y) (g.map (f.obj x) (f.obj y))
  · obtain ⟨x, ⟨e⟩⟩ := hfg.2.mem_essImage ((forgetHo g).obj y)
    let invImage := underlyingFullyFaithful (transport (homotopyBase V) g) fun x y =>
      Localization.inverts (weakEquivalences V).Q (weakEquivalences V) _
        ((weakEquivalence_iff _).mp (hg.1 x y))
    exact ⟨x, ⟨invImage.preimageIso e⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem enrichedWeakEquivalence_cancel_f (allCofibrant : ∀ X : V, IsCofibrant X)
    (hf : enrichedWeakEquivalences V f) (hfg : enrichedWeakEquivalences V (f ≫ g)) :
    enrichedWeakEquivalences V g := by
  refine ⟨fun x y => ?_, ⟨fun z => ?_⟩⟩
  · obtain ⟨a, ⟨e⟩⟩ := hf.2.mem_essImage x
    obtain ⟨b, ⟨e'⟩⟩ := hf.2.mem_essImage y
    have := hf.1 a b
    have : WeakEquivalence (f.map a b ≫ g.map (f.obj a) (f.obj b)) := hfg.1 a b
    have hg : WeakEquivalence (g.map (f.obj a) (f.obj b)) :=
      weakEquivalence_of_precomp (f.map a b) (g.map (f.obj a) (f.obj b))
    let L := homotopyBase V
    let G := transport L g
    have : IsIso (G.map ((forgetHo f).obj a) ((forgetHo f).obj b)) :=
      Localization.inverts (weakEquivalences V).Q (weakEquivalences V) _
        ((weakEquivalence_iff _).mp hg)
    have : IsIso ((weakEquivalences V).Q.map (g.map x y)) :=
      EnrichedHomTransport.localIso_of_iso G e e'
    exact weakEquivalence_of_localized_iso (weakEquivalences V).Q allCofibrant _
  · obtain ⟨x, ⟨e⟩⟩ := hfg.2.mem_essImage z
    exact ⟨f.obj x, ⟨e⟩⟩

end

end HigherToposTheory.EnrichedModel
