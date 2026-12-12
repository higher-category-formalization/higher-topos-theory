module

public import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
public import LeanFormalizations.Quasicategories.SimplicialComponentCategory

/-!
# The ordinary action of a simplicial functor

For [HTT Definition 1.2.10.1, p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61),
the ordinary category has the original objects and the components of each simplicial
hom as arrows. In any geometric localization L, these arrows are the maps from
LΔ[0] to the corresponding localized hom. Composition pairs two such points and
applies the image of the original enriched composition.

Essential surjectivity can thus be tested on pairs of vertices whose composites
are joined to the identities after realization. The pairing here computes maps
out of a point. The product comparison in H for arbitrary sources is separate.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory CartesianMonoidalCategory SSet Simplicial
open LeanFormalizations.Quasicategories.SimplicialComponents

universe u v w v₁ v₂

namespace HigherToposTheory
noncomputable section

variable {H : Type v} [Category.{w} H] (L : SSet.{u} ⥤ H)
  [L.IsLocalization simplicialGeometricWeakEquivalences]

/-- Pairs of maps from a localized simplex have a unique lift to the localized product. -/
def localizedSimplexProduct (m : SimplexCategory) (X Y : SSet.{u}) :
    (L.obj (stdSimplex.obj m) ⟶ L.obj (X ⊗ Y)) ≃
      (L.obj (stdSimplex.obj m) ⟶ L.obj X) × (L.obj (stdSimplex.obj m) ⟶ L.obj Y) :=
  (localizedSimplexEquiv L m (X ⊗ Y)).symm.trans
    ((π₀ProdEquiv X Y).trans ((localizedSimplexEquiv L m X).prodCongr
      (localizedSimplexEquiv L m Y)))

/-- The comparison consists of the images of the two projections. -/
theorem localizedSimplexProduct_apply (m : SimplexCategory) (X Y : SSet.{u})
    (a : L.obj (stdSimplex.obj m) ⟶ L.obj (X ⊗ Y)) :
    localizedSimplexProduct L m X Y a = (a ≫ L.map (fst X Y), a ≫ L.map (snd X Y)) := by
  obtain ⟨p, rfl⟩ := (localizedSimplexEquiv L m (X ⊗ Y)).surjective a
  simp only [localizedSimplexProduct, Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [← localizedSimplexEquiv_naturality, ← localizedSimplexEquiv_naturality]
  obtain ⟨q, rfl⟩ := π₀.mk_surjective p
  rw [π₀ProdEquiv_mk]
  rfl

/-- The lift of two represented points is represented by the pair of vertices. -/
theorem localizedSimplexProduct_symm_mk (m : SimplexCategory) {X Y : SSet.{u}}
    (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    (localizedSimplexProduct L m X Y).symm
      (localizedSimplexEquiv L m X (π₀.mk x), localizedSimplexEquiv L m Y (π₀.mk y)) =
      localizedSimplexEquiv L m (X ⊗ Y) (π₀.mk (X := X ⊗ Y) (x, y)) := by
  apply (localizedSimplexProduct L m X Y).injective
  rw [Equiv.apply_symm_apply, localizedSimplexProduct_apply,
    ← localizedSimplexEquiv_naturality, ← localizedSimplexEquiv_naturality]
  rfl

namespace SimplicialFunctor

variable {C : Type v₁} {D : Type v₂} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]

/-- Arrows in the ordinary category are points of the corresponding localized hom. -/
def localizedHomEquiv (x y : C) :
    (of.{u} x ⟶ of.{u} y) ≃ (L.obj Δ[0] ⟶ L.obj (x ⟶[SSet.{u}] y)) :=
  (homEquiv x y).trans (localizedSimplexEquiv L ⦋0⦌ _)

variable {x y z : C}

/-- A vertex acts by its actual Yoneda map after localization. -/
theorem localizedHomEquiv_homMk (f : (x ⟶[SSet.{u}] y) _⦋0⦌) :
    localizedHomEquiv L x y (homMk f) = L.map (SSet.yonedaEquiv.symm f) :=
  localizedSimplexEquiv_vertex L f

/-- Ordinary identities are represented by the original unit vertices. -/
theorem localizedHomEquiv_id (x : C) :
    localizedHomEquiv L x x (𝟙 (of x)) =
      L.map (SSet.yonedaEquiv.symm ((eId SSet.{u} x).app _ PUnit.unit)) := by
  rw [← homMk_id, localizedHomEquiv_homMk]

/-- Pair the localized points and postcompose with the actual composition map. -/
theorem localizedHomEquiv_comp (a : of.{u} x ⟶ of.{u} y) (b : of.{u} y ⟶ of.{u} z) :
    localizedHomEquiv L x z (a ≫ b) =
      (localizedSimplexProduct L ⦋0⦌ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z)).symm
        (localizedHomEquiv L x y a, localizedHomEquiv L y z b) ≫ L.map (eComp SSet.{u} x y z) := by
  obtain ⟨f, rfl⟩ := homMk_surjective x y a
  obtain ⟨g, rfl⟩ := homMk_surjective y z b
  rw [homMk_comp]
  simp only [localizedHomEquiv, Equiv.trans_apply]
  rw [show homEquiv x y (homMk f) = π₀.mk f from rfl,
    show homEquiv y z (homMk g) = π₀.mk g from rfl, localizedSimplexProduct_symm_mk]
  exact localizedSimplexEquiv_naturality L ⦋0⦌ (eComp SSet.{u} x y z)
    (π₀.mk (X := (x ⟶[SSet.{u}] y) ⊗ (y ⟶[SSet.{u}] z)) (f, g))

variable (F : EnrichedFunctor SSet.{u} C D)

/-- The ordinary action on every arrow is induced by the localized hom map. -/
theorem localizedHomEquiv_map (a : of.{u} x ⟶ of.{u} y) :
    localizedHomEquiv L (F.obj x) (F.obj y) ((componentFunctor F).map a) =
      localizedHomEquiv L x y a ≫ L.map (F.map x y) :=
  localizedSimplexEquiv_naturality L ⦋0⦌ (F.map x y) _

/-- HTT Definition 1.2.10.1, essential surjectivity for a simplicial functor. -/
@[expose] def IsEssentiallySurjective : Prop :=
  (componentFunctor F).EssSurj

private theorem mk_eq_iff_joined {X : SSet.{u}} (f g : X _⦋0⦌) :
    π₀.mk f = π₀.mk g ↔ Joined (realizedVertex f) (realizedVertex g) := by
  rw [← (realizationComponentEquiv X).injective.eq_iff,
    realizationComponentEquiv_mk, realizationComponentEquiv_mk]
  exact ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

private theorem composite_eq_id_iff (f : (x ⟶[SSet.{u}] y) _⦋0⦌) (g : (y ⟶[SSet.{u}] x) _⦋0⦌) :
    homMk f ≫ homMk g = 𝟙 (of x) ↔
      Joined (realizedVertex ((eComp SSet.{u} x y x).app _ (f, g)))
        (realizedVertex ((eId SSet.{u} x).app _ PUnit.unit)) := by
  rw [homMk_comp, ← homMk_id]
  exact mk_eq_iff_joined ((eComp SSet.{u} x y x).app _ (f, g))
    ((eId SSet.{u} x).app _ PUnit.unit)

/-- Essential surjectivity needs inverse equations up to paths in the realized endomorphism spaces. -/
theorem isEssentiallySurjective_iff :
    IsEssentiallySurjective F ↔ ∀ y : D, ∃ (x : C)
      (f : (F.obj x ⟶[SSet.{u}] y) _⦋0⦌) (g : (y ⟶[SSet.{u}] F.obj x) _⦋0⦌),
      Joined (realizedVertex ((eComp SSet.{u} (F.obj x) y (F.obj x)).app _ (f, g)))
        (realizedVertex ((eId SSet.{u} (F.obj x)).app _ PUnit.unit)) ∧
      Joined (realizedVertex ((eComp SSet.{u} y (F.obj x) y).app _ (g, f)))
        (realizedVertex ((eId SSet.{u} y).app _ PUnit.unit)) := by
  constructor
  · intro h y
    obtain ⟨x, ⟨i⟩⟩ := h.mem_essImage (of y)
    obtain ⟨f, hf⟩ := homMk_surjective (F.obj x) y i.hom
    obtain ⟨g, hg⟩ := homMk_surjective y (F.obj x) i.inv
    exact ⟨x, f, g, (composite_eq_id_iff f g).1 (by rw [hf, hg]; exact i.hom_inv_id),
      (composite_eq_id_iff g f).1 (by rw [hf, hg]; exact i.inv_hom_id)⟩
  · intro h
    constructor
    intro t
    let y : D := t
    obtain ⟨x, f, g, hfg, hgf⟩ := h y
    exact ⟨of x, ⟨{
      hom := homMk (x := F.obj x) (y := y) f
      inv := homMk (x := y) (y := F.obj x) g
      hom_inv_id := (composite_eq_id_iff (x := F.obj x) (y := y) f g).2 hfg
      inv_hom_id := (composite_eq_id_iff (x := y) (y := F.obj x) g f).2 hgf }⟩⟩

/-- Under the H-valued hom test, essential surjectivity detects ordinary equivalences. -/
theorem IsFullyFaithful.isEquivalence_iff (h : IsFullyFaithful F) :
    (componentFunctor F).IsEquivalence ↔ IsEssentiallySurjective F :=
  (LeanFormalizations.Quasicategories.SimplicialComponents.isEquivalence_iff F).trans
    (and_iff_right h.bijective_mapπ₀)

end SimplicialFunctor
end
end HigherToposTheory
