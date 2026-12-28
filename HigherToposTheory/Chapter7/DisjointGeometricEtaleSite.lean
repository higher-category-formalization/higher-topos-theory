module

public import HigherToposTheory.Chapter7.GeometricPointEtaleSite
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# The small étale site of a disjoint union of separably closed points
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Limits Opposite AlgebraicGeometry

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} (K : I → Type u) [∀ i, Field (K i)]

abbrev summands (i : I) : Scheme.{u} := GeometricPointEtale.base (K i)

abbrev base : Scheme.{u} := ∐ summands K

abbrev etaleTopology := Scheme.smallEtaleTopology (base K)

/-- The actual open-and-closed summand, as an object of the small étale site. -/
def chart (i : I) : (base K).Etale :=
  MorphismProperty.Over.mk ⊤ (Sigma.ι (summands K) i)
    (inferInstanceAs (Etale (Sigma.ι (summands K) i)))

def inclusion : Discrete I ⥤ (base K).Etale :=
  Discrete.functor (chart K)

/-- Applying the inverse coproduct homeomorphism recovers the summand of a point. -/
def component (x : base K) : I :=
  ((sigmaMk (summands K)).symm x).1

@[simp] theorem component_ι (i : I) (x : summands K i) :
    component K (Sigma.ι (summands K) i x) = i := by
  rw [← sigmaMk_mk]
  exact congrArg Sigma.fst ((sigmaMk (summands K)).symm_apply_apply ⟨i, x⟩)

set_option backward.isDefEq.respectTransparency false in
theorem chart_hom_index {i j : I} (f : chart K i ⟶ chart K j) : i = j := by
  let a : summands K i ⟶ summands K j := f.left
  have h : a ≫ Sigma.ι (summands K) j = Sigma.ι (summands K) i :=
    MorphismProperty.Over.w f
  let x : summands K i := default
  calc
    i = component K (Sigma.ι (summands K) i x) := (component_ι K i x).symm
    _ = component K (Sigma.ι (summands K) j (a x)) :=
      (congrArg (fun g : summands K i ⟶ base K ↦ component K (g x)) h).symm
    _ = j := component_ι K j (a x)

instance inclusionFull : (inclusion K).Full where
  map_surjective {X Y} f := by
    let h : X.as = Y.as := chart_hom_index K f
    let g : X ⟶ Y := Discrete.eqToHom h
    refine ⟨g, MorphismProperty.Over.Hom.ext ?_⟩
    apply (cancel_mono (Sigma.ι (summands K) Y.as)).mp
    exact (MorphismProperty.Over.w ((inclusion K).map g)).trans
      (MorphismProperty.Over.w f).symm

instance inclusionFaithful : (inclusion K).Faithful where
  map_injective _ := Subsingleton.elim _ _

variable [∀ i, IsSepClosed (K i)]

/-- Every point is hit by an actual section over the corresponding summand of the base. -/
theorem exists_chart (T : (base K).Etale) (x : T.left) :
    ∃ (i : I) (f : chart K i ⟶ T), f.left (default : summands K i) = x := by
  obtain ⟨⟨i, y⟩, hy⟩ := (sigmaMk (summands K)).surjective (T.hom x)
  rw [sigmaMk_mk, Subsingleton.elim y (default : summands K i)] at hy
  obtain ⟨f, hf, hx⟩ := Scheme.exists_fac_of_etale_of_isSepClosed
    T.hom (Sigma.ι (summands K) i) x hy.symm
  exact ⟨i, MorphismProperty.Over.homMk f hf, hx⟩

abbrev ChartSections (T : (base K).Etale) := Σ i : I, chart K i ⟶ T

theorem chartSections_cover (T : (base K).Etale) :
    Sieve.ofArrows (fun a : ChartSections K T ↦ chart K a.1) (fun a ↦ a.2) ∈
      etaleTopology K T := by
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff (fun a : ChartSections K T ↦ a.2)).2
  ext x
  obtain ⟨i, f, hf⟩ := exists_chart K T x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  exact ⟨⟨i, f⟩, (default : summands K i), hf⟩

instance coverDense : (inclusion K).IsCoverDense (etaleTopology K) where
  is_cover T := by
    refine (etaleTopology K).superset_covering ?_ (chartSections_cover K T)
    rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    intro a
    exact Presieve.in_coverByImage (inclusion K) (Y := ⟨a.1⟩) a.2

def topology : GrothendieckTopology (Discrete I) :=
  (inclusion K).inducedTopology (etaleTopology K)

instance denseSubsite : (inclusion K).IsDenseSubsite (topology K) (etaleTopology K) :=
  inferInstanceAs ((inclusion K).IsDenseSubsite
    ((inclusion K).inducedTopology (etaleTopology K)) (etaleTopology K))

instance oneHypercoverDense :
    (inclusion K).IsOneHypercoverDense.{u} (topology K) (etaleTopology K) :=
  Functor.IsOneHypercoverDense.of_hasPullbacks
    (fun T ↦ ⟨ChartSections K T, fun a ↦ ⟨a.1⟩, fun a ↦ a.2, chartSections_cover K T⟩)

/-- The same basis consists of actual affine étale objects. -/
def affineChart (i : I) : (base K).AffineEtale :=
  Scheme.AffineEtale.mk (Sigma.ι (summands K) i)

def affineInclusion : Discrete I ⥤ (base K).AffineEtale :=
  Discrete.functor (affineChart K)

instance affineCoverDense :
    (affineInclusion K).IsCoverDense (Scheme.AffineEtale.topology (base K)) where
  is_cover T := by
    let F := Scheme.AffineEtale.Spec (base K)
    rw [Scheme.AffineEtale.topology, F.mem_inducedTopology_iff_of_isCoverDense]
    refine (etaleTopology K).superset_covering ?_ (chartSections_cover K (F.obj T))
    rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
    intro a
    let f : (affineInclusion K).obj ⟨a.1⟩ ⟶ T := F.preimage a.2
    exact ⟨_, f, 𝟙 _, Presieve.in_coverByImage (affineInclusion K) (Y := ⟨a.1⟩) f,
      ((Category.id_comp _).trans (F.map_preimage (X := (affineInclusion K).obj ⟨a.1⟩) (Y := T) a.2)).symm⟩

/-- A basis object has only the maximal covering sieve. -/
theorem topology_eq_bot : topology K = ⊥ := by
  refine le_antisymm (fun X R h ↦ ?_) bot_le
  change R = ⊤
  by_contra hR
  have hbot : R = ⊥ := by
    apply le_antisymm _ bot_le
    intro Y f hf
    have hY : Y = X := IsDiscrete.eq_of_hom f
    subst Y
    have he : f = 𝟙 X := Subsingleton.elim _ _
    subst f
    exact (hR (Sieve.id_mem_iff_eq_top.1 hf)).elim
  have hc := ((inclusion K).mem_inducedTopology_iff_of_isCoverDense
    (etaleTopology K) R).1 h
  rw [hbot, Sieve.functorPushforward_bot] at hc
  let g : ∀ _ : Empty, chart K X.as ⟶ chart K X.as := fun i ↦ i.elim
  have hcover : Sieve.ofArrows _ g ∈ etaleTopology K (chart K X.as) := by
    change (⊥ : Sieve (chart K X.as)) ∈ etaleTopology K (chart K X.as) at hc
    simpa [Sieve.ofArrows, Presieve.ofArrows_of_isEmpty] using hc
  have he := (Scheme.ofArrows_mem_smallEtaleTopology_iff g).1 hcover
  have hx : (default : summands K X.as) ∈ ⋃ i, Set.range (g i).left :=
    he ▸ Set.mem_univ _
  exact (Set.mem_iUnion.1 hx).elim (fun i ↦ i.elim)

/-- Literal restriction to the disjoint geometric charts is a strict simplicial sheaf comparison. -/
def simplicialSheafEquiv :
    Sheaf (topology K) SSet.{u} ≌ Sheaf (etaleTopology K) SSet.{u} :=
  letI := Functor.isEquivalence_of_isOneHypercoverDense
    (inclusion K) (topology K) (etaleTopology K) SSet.{u}
  Functor.IsDenseSubsite.sheafEquiv (topology K) (etaleTopology K) (inclusion K) SSet.{u}

section TwoComponents

variable (L : Type u) [Field L]

abbrev Two := ULift.{u} Bool
abbrev twoFields (_ : Two.{u}) := L

/-- The actual scheme automorphism given by switching the two open summands. -/
def swap : base (twoFields L) ⟶ base (twoFields L) :=
  Sigma.desc fun i : Two.{u} ↦ Sigma.ι (summands (twoFields L)) ⟨!i.down⟩

theorem swap_chart (i : Two.{u}) :
    Sigma.ι (summands (twoFields L)) i ≫ swap L =
      Sigma.ι (summands (twoFields L)) ⟨!i.down⟩ :=
  Sigma.ι_comp_desc _ i

theorem swap_involution : swap L ≫ swap L = 𝟙 _ := by
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc, swap_chart, swap_chart, Category.comp_id]
  cases i with
  | up i => cases i <;> rfl

/-- The two points of the source have distinct labels, and the scheme map moves both. -/
theorem swap_component (i : Two.{u}) :
    component (twoFields L) (swap L (Sigma.ι (summands (twoFields L)) i
      (default : GeometricPointEtale.base L))) = (⟨!i.down⟩ : Two.{u}) := by
  calc
    _ = component (twoFields L) ((Sigma.ι (summands (twoFields L)) i ≫ swap L)
        (default : GeometricPointEtale.base L)) := rfl
    _ = _ := by rw [swap_chart, component_ι]

theorem swap_moves_component (i : Two.{u}) :
    component (twoFields L) (swap L (Sigma.ι (summands (twoFields L)) i
      (default : GeometricPointEtale.base L))) ≠ i := by
  rw [swap_component]
  cases i with
  | up i => cases i <;> decide

end TwoComponents

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
