module

public import HigherToposTheory.Chapter1.CoherentRealizationComponents
public import LeanFormalizations.Quasicategories.RightMappingComparison

/-!
# Full faithfulness of simplicial maps

[HTT Definition 1.2.10.1, p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61)
tests full faithfulness at every pair of objects by an isomorphism in H.
For arbitrary simplicial sets we use the hom objects of coherent realization
([Definition 1.1.5.14, p. 25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=43))
and the localization at geometric weak equivalences (p. 19).

The shared `realizedHomMap` already used in the right mapping space comparison
transports both endpoints along the vertex identification. We prove the test on
these very maps and compute the ordinary functor on every localized point.
A comparison with right mapping spaces needs other hypotheses. The geometric
localization's monoidal structure is a separate question.
-/

public section

open CategoryTheory SSet Opposite
open LeanFormalizations.Quasicategories.SimplicialComponents
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u v w

namespace HigherToposTheory
noncomputable section

variable {X Y : SSet.{u}} {H : Type v} [Category.{w} H] (L : SSet.{u} ⥤ H)
  [L.IsLocalization simplicialGeometricWeakEquivalences]

namespace SimplicialMap

/-- The H-valued hom condition of Definition 1.2.10.1 for a map of simplicial sets. -/
@[expose] def IsFullyFaithful (f : X ⟶ Y) : Prop :=
  SimplicialFunctor.IsFullyFaithful (coherentRealization.map f)

/-- The ordinary condition of Definition 1.2.10.1 for a map of simplicial sets. -/
@[expose] def IsEssentiallySurjective (f : X ⟶ Y) : Prop :=
  (mapHomotopyCategory f).EssSurj

theorem isEssentiallySurjective_iff (f : X ⟶ Y) :
    IsEssentiallySurjective f ↔
      SimplicialFunctor.IsEssentiallySurjective (coherentRealization.map f) :=
  (coherentRealization_isEssentiallySurjective_iff f).symm

private theorem vertex_surjective (X : SSet.{u}) :
    Function.Surjective (vertex coherentRealization coherentRealizationObjectsIso (X := X)) := by
  intro a
  exact ⟨coherentRealizationObjectsIso.hom.app X a,
    ConcreteCategory.congr_hom (coherentRealizationObjectsIso.hom_inv_id_app X) a⟩

/-- It suffices to test the actual hom maps between the given vertex labels.
Both endpoint transports are isomorphisms before localization. -/
theorem isFullyFaithful_iff (f : X ⟶ Y) :
    IsFullyFaithful f ↔ ∀ x y : X _⦋0⦌, IsIso (L.map
      (realizedHomMap coherentRealization coherentRealizationObjectsIso f (x := x) (y := y)
        rfl rfl)) := by
  rw [IsFullyFaithful, SimplicialFunctor.isFullyFaithful_iff L]
  simp only [realizedHomMap, homMap, Functor.map_comp, isIso_comp_right_iff]
  constructor
  · exact fun h x y ↦ h _ _
  · intro h a b
    obtain ⟨x, rfl⟩ := vertex_surjective X a
    obtain ⟨y, rfl⟩ := vertex_surjective X b
    exact h x y

end SimplicialMap

/-- The components of a coherent hom are exactly the ordinary arrows between
the original vertices. -/
def coherentHomEquiv (x y : X _⦋0⦌) :
    π₀ (realizedHom coherentRealization coherentRealizationObjectsIso x y) ≃
      (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :=
  (homEquiv _ _).symm.trans
    ((Cat.equivOfIso (coherentRealizationComponentsIso.app X)).fullyFaithfulFunctor.homEquiv.trans
      (Iso.homCongr (eqToIso (coherentRealizationComponentsIso_vertex x))
        (eqToIso (coherentRealizationComponentsIso_vertex y))))

private theorem hom_square {A B : SCat.{u}}
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    (F : EnrichedFunctor SSet.{u} A B) (G : C ⥤ D)
    (P : ComponentCategory.{u} A ⥤ C) (Q : ComponentCategory.{u} B ⥤ D)
    (h : componentFunctor F ⋙ Q = P ⋙ G)
    {a b : A} {c d : B} {x y : C}
    (ha : F.obj a = c) (hb : F.obj b = d)
    (hx : P.obj (of a) = x) (hy : P.obj (of b) = y)
    (hc : Q.obj (of c) = G.obj x) (hd : Q.obj (of d) = G.obj y)
    (p : π₀ (a ⟶[SSet.{u}] b)) :
    eqToHom hc.symm ≫ Q.map ((homEquiv c d).symm (mapπ₀ (homMap F ha hb) p)) ≫ eqToHom hd =
      G.map (eqToHom hx.symm ≫ P.map ((homEquiv a b).symm p) ≫ eqToHom hy) := by
  subst c d x y
  simp only [homMap, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact ((conj_eqToHom_iff_heq _ _ hc.symm hd.symm).2
    (Functor.hcongr_hom h ((homEquiv a b).symm p)).symm).symm

/-- The transported map on components realizes the ordinary action of f. -/
theorem coherentHomEquiv_naturality (f : X ⟶ Y) (x y : X _⦋0⦌)
    (p : π₀ (realizedHom coherentRealization coherentRealizationObjectsIso x y)) :
    coherentHomEquiv (f.app _ x) (f.app _ y)
        (mapπ₀ (realizedHomMap coherentRealization coherentRealizationObjectsIso f
          (x := x) (y := y) rfl rfl) p) =
      (mapHomotopyCategory f).map (coherentHomEquiv x y p) :=
  hom_square (coherentRealization.map f) (mapHomotopyCategory f)
    (coherentRealizationComponentsIso.hom.app X).toFunctor
    (coherentRealizationComponentsIso.hom.app Y).toFunctor
    (coherentRealizationComponentsIso_naturality f)
    (vertex_map coherentRealization coherentRealizationObjectsIso f x)
    (vertex_map coherentRealization coherentRealizationObjectsIso f y)
    (coherentRealizationComponentsIso_vertex x) (coherentRealizationComponentsIso_vertex y)
    (coherentRealizationComponentsIso_vertex (f.app _ x))
    (coherentRealizationComponentsIso_vertex (f.app _ y)) p

/-- Maps from the localized point into the coherent hom are the ordinary arrows. -/
def localizedCoherentHomEquiv (x y : X _⦋0⦌) :
    (L.obj Δ[0] ⟶ L.obj (realizedHom coherentRealization coherentRealizationObjectsIso x y)) ≃
      (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :=
  (localizedSimplexEquiv L ⦋0⦌ _).symm.trans (coherentHomEquiv x y)

/-- Postcomposition by the actual H-valued map is the ordinary homotopy category action. -/
theorem localizedCoherentHomEquiv_naturality (f : X ⟶ Y) (x y : X _⦋0⦌)
    (p : L.obj Δ[0] ⟶ L.obj (realizedHom coherentRealization coherentRealizationObjectsIso x y)) :
    localizedCoherentHomEquiv L (f.app _ x) (f.app _ y)
        (p ≫ L.map (realizedHomMap coherentRealization coherentRealizationObjectsIso f
          (x := x) (y := y) rfl rfl)) =
      (mapHomotopyCategory f).map (localizedCoherentHomEquiv L x y p) := by
  obtain ⟨a, rfl⟩ := (localizedSimplexEquiv L ⦋0⦌ _).surjective p
  rw [← localizedSimplexEquiv_naturality]
  unfold localizedCoherentHomEquiv
  erw [Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.trans_apply (localizedSimplexEquiv L ⦋0⦌ _).symm (coherentHomEquiv x y),
    Equiv.symm_apply_apply]
  exact coherentHomEquiv_naturality f x y a

namespace SimplicialMap

/-- Exactly the component bijections detected by ordinary full faithfulness. -/
theorem ordinaryFullyFaithful_iff (f : X ⟶ Y) :
    Nonempty (mapHomotopyCategory f).FullyFaithful ↔
      ∀ x y : X _⦋0⦌, Function.Bijective (mapπ₀
        (realizedHomMap coherentRealization coherentRealizationObjectsIso f
          (x := x) (y := y) rfl rfl)) := by
  rw [Functor.FullyFaithful.nonempty_iff_map_bijective]
  have e (x y : X _⦋0⦌) :
      Function.Bijective ((mapHomotopyCategory f).map
        (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk y)) ↔
      Function.Bijective (mapπ₀ (realizedHomMap coherentRealization
        coherentRealizationObjectsIso f (x := x) (y := y) rfl rfl)) := by
    rw [← Function.Bijective.of_comp_iff _ (coherentHomEquiv x y).bijective,
      ← (coherentHomEquiv (f.app _ x) (f.app _ y)).bijective.of_comp_iff']
    exact iff_of_eq (congrArg Function.Bijective (funext fun p ↦
      (coherentHomEquiv_naturality f x y p).symm))
  constructor
  · exact fun h x y ↦ (e x y).1 (h _ _)
  · intro h a b
    induction a using HomotopyCategory.rec with
    | mk x =>
      induction b using HomotopyCategory.rec with
      | mk y => exact (e x y).2 (h x y)

variable {f : X ⟶ Y}

/-- H-valued full faithfulness implies ordinary full faithfulness. -/
theorem IsFullyFaithful.ordinary (h : IsFullyFaithful f) :
    Nonempty (mapHomotopyCategory f).FullyFaithful := by
  apply (ordinaryFullyFaithful_iff f).2
  exact fun x y ↦ bijective_mapπ₀_of_localized_isIso simplicialGeometricWeakEquivalences.Q _
    ((isFullyFaithful_iff simplicialGeometricWeakEquivalences.Q f).1 h x y)

/-- Under the H-valued test, essential surjectivity detects ordinary equivalence. -/
theorem IsFullyFaithful.isEquivalence_iff (h : IsFullyFaithful f) :
    (mapHomotopyCategory f).IsEquivalence ↔ IsEssentiallySurjective f := by
  obtain ⟨ff⟩ := h.ordinary
  exact ⟨fun e ↦ e.essSurj, fun hs ↦ ⟨ff.faithful, ff.full, hs⟩⟩

end SimplicialMap
end
end HigherToposTheory
