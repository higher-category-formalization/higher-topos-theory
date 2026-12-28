module

public import HigherToposTheory.Chapter7.GeometricPointEtaleSite
public import Mathlib.CategoryTheory.Sites.DenseSubsite.OneHypercoverDense
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-! Site comparisons at the geometric point, with explicit sections and constants. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Limits Opposite AlgebraicGeometry

namespace HigherToposTheory.HypercoverInitiality.GeometricPointEtale

universe u

variable (K : Type u) [Field K] [IsSepClosed K]

abbrev etaleTopology := Scheme.smallEtaleTopology (base K)

/-- The family of all geometric point sections into an étale scheme covers that scheme. -/
theorem pointSections_cover (T : (base K).Etale) :
    Sieve.ofArrows (fun _ : point K ⟶ T ↦ point K) (fun f ↦ f) ∈ etaleTopology K T := by
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff (fun f : point K ⟶ T ↦ f)).2
  ext x
  obtain ⟨f, hf⟩ := exists_chart K T x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  exact ⟨f, closedPoint K, hf⟩

/-- Checking all sections from the point detects covers in the actual small étale site. -/
theorem cover_iff_pointSections {T : (base K).Etale} (R : Sieve T) :
    R ∈ etaleTopology K T ↔ ∀ f : point K ⟶ T, R f := by
  refine ⟨?_, fun h ↦ (etaleTopology K).superset_covering ?_ (pointSections_cover K T)⟩
  · intro h f
    obtain ⟨I, U, g, rfl⟩ := R.exists_eq_ofArrows
    have hc := (Scheme.ofArrows_mem_smallEtaleTopology_iff g).1 h
    have hx : f.left (closedPoint K) ∈ ⋃ i, Set.range (g i).left := hc ▸ Set.mem_univ _
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 hx
    obtain ⟨a, ha⟩ := exists_chart K (U i) y
    have he : a ≫ g i = f := chart_injective K T (by
      change (a.left ≫ (g i).left) (closedPoint K) = f.left (closedPoint K)
      rw [Scheme.Hom.comp_apply, ha, hy])
    exact he ▸ (Sieve.ofArrows _ g).downward_closed (Sieve.ofArrows_mk _ g i) a
  · rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    exact h

instance denseSubsite : (inclusion K).IsDenseSubsite (topology K) (etaleTopology K) := by
  change (inclusion K).IsDenseSubsite ((inclusion K).inducedTopology (etaleTopology K))
    (etaleTopology K)
  infer_instance

instance oneHypercoverDense :
    (inclusion K).IsOneHypercoverDense.{u} (topology K) (etaleTopology K) :=
  Functor.IsOneHypercoverDense.of_hasPullbacks
    (fun T ↦ ⟨point K ⟶ T, fun _ ↦ star, fun f ↦ f, pointSections_cover K T⟩)

theorem topology_eq_bot : topology K = ⊥ := by
  refine le_antisymm (fun U R h ↦ ?_) bot_le
  have hU : U = star := Subsingleton.elim _ _
  subst U
  have hcover := ((inclusion K).mem_inducedTopology_iff_of_isCoverDense (etaleTopology K) R).1 h
  have hid : R.functorPushforward (inclusion K) (𝟙 ((inclusion K).obj star)) :=
    (cover_iff_pointSections K _).1 hcover (𝟙 (point K))
  have hmem : R (𝟙 star) :=
    (Sieve.mem_functorPushforward_iff_of_full_of_faithful (F := inclusion K) R (𝟙 star)).1
      (by rw [(inclusion K).map_id]; exact hid)
  change R = ⊤
  exact Sieve.id_mem_iff_eq_top.1 hmem

instance simplicialSheafRestrictionEquivalence :
    ((inclusion K).sheafPushforwardContinuous SSet.{u} (topology K) (etaleTopology K)).IsEquivalence :=
  Functor.isEquivalence_of_isOneHypercoverDense (inclusion K) (topology K) (etaleTopology K) SSet.{u}

/-- Restriction of strict simplicial sheaves along the actual dense inclusion. -/
def simplicialSheafEquiv :
    Sheaf (topology K) SSet.{u} ≌ Sheaf (etaleTopology K) SSet.{u} :=
  Functor.IsDenseSubsite.sheafEquiv (topology K) (etaleTopology K) (inclusion K) SSet.{u}

def sectionsOnBasis : Sheaf (topology K) SSet.{u} ⥤ SSet.{u} :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op star)

def sectionsOnEtale : Sheaf (etaleTopology K) SSet.{u} ⥤ SSet.{u} :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (point K))

/-- The strict sheaf equivalence identifies global sections by evaluation at the same scheme. -/
def simplicialSheafSectionsIso :
    (simplicialSheafEquiv K).inverse ⋙ sectionsOnBasis K ≅ sectionsOnEtale K :=
  Iso.refl _

instance basisSimplicialSheafify : HasSheafify (topology K) SSet.{u} := by
  rw [topology_eq_bot K]
  infer_instance

instance etaleSimplicialSheafify : HasSheafify (etaleTopology K) SSet.{u} :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence (A := SSet.{u}) (topology K) (etaleTopology K)
    (inclusion K)

def constantsOnBasis : SSet.{u} ⥤ Sheaf (topology K) SSet.{u} :=
  Functor.const _ ⋙ presheafToSheaf _ _

def constantsOnEtale : SSet.{u} ⥤ Sheaf (etaleTopology K) SSet.{u} :=
  Functor.const _ ⋙ presheafToSheaf _ _

/-- Restricting the sheafification of the literal constant recovers the basis constant. -/
def simplicialSheafConstantsIso :
    constantsOnBasis K ≅ constantsOnEtale K ⋙ (simplicialSheafEquiv K).inverse :=
  isoWhiskerLeft (Functor.const ((base K).Etale)ᵒᵖ)
    (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility
      (topology K) (etaleTopology K) (inclusion K) SSet.{u})

end HigherToposTheory.HypercoverInitiality.GeometricPointEtale
