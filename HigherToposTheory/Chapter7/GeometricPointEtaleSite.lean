module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# The one-object étale basis of a separably closed point
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HigherToposTheory.HypercoverInitiality.GeometricPointEtale

universe u

variable (K : Type u) [Field K]

abbrev base := Spec (CommRingCat.of K)

/-- The geometric point itself, as an object of its small étale site. -/
def point : (base K).Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 (base K)) inferInstance

abbrev closedPoint : (point K).left := (default : base K)

abbrev Chart := Discrete PUnit.{u + 1}

abbrev star : Chart.{u} := ⟨PUnit.unit⟩

def inclusion : Chart.{u} ⥤ (base K).Etale :=
  Functor.fromPUnit (point K)

theorem point_hom_eq_id (f : point K ⟶ point K) : f.left = 𝟙 (base K) := by
  have h := MorphismProperty.Over.w f
  change f.left ≫ 𝟙 (base K) = 𝟙 (base K) at h
  exact (Category.comp_id _).symm.trans h

instance : (inclusion K).Full where
  map_surjective {X Y} f := by
    let g : X ⟶ Y := Discrete.eqToHom (Subsingleton.elim X.as Y.as)
    refine ⟨g, MorphismProperty.Over.Hom.ext ?_⟩
    exact (point_hom_eq_id K ((inclusion K).map g)).trans (point_hom_eq_id K f).symm

instance : (inclusion K).Faithful where
  map_injective _ := Subsingleton.elim _ _

variable [IsSepClosed K]

/-- Each point of an étale scheme over the geometric point gives a chart inclusion. -/
theorem exists_chart (T : (base K).Etale) (x : T.left) :
    ∃ f : point K ⟶ T, f.left (closedPoint K) = x := by
  obtain ⟨f, hf, hx⟩ := Scheme.exists_fac_of_etale_of_isSepClosed
    T.hom (𝟙 (base K)) x (Subsingleton.elim (α := base K) _ _)
  exact ⟨MorphismProperty.Over.homMk f hf, hx⟩

/-- The actual étale topology is covered by charts with source the geometric point. -/
instance coverDense : (inclusion K).IsCoverDense (Scheme.smallEtaleTopology (base K)) where
  is_cover T := by
    refine (Scheme.smallEtaleTopology (base K)).superset_covering ?_
      ((Scheme.ofArrows_mem_smallEtaleTopology_iff
        (Z := fun _ : point K ⟶ T ↦ point K) (fun f ↦ f)).2 ?_)
    · rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
      intro f
      exact Presieve.in_coverByImage (inclusion K) (Y := star) f
    · ext x
      obtain ⟨f, hf⟩ := exists_chart K T x
      simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
      exact ⟨f, closedPoint K, hf⟩

def topology : GrothendieckTopology Chart.{u} :=
  (inclusion K).inducedTopology (Scheme.smallEtaleTopology (base K))

/-- Restriction to the one-object basis is a comparison with the actual ordinary étale topos. -/
def sheafEquiv :
    Sheaf (topology K) (Type u) ≌ Sheaf (Scheme.smallEtaleTopology (base K)) (Type u) :=
  (inclusion K).sheafInducedTopologyEquivOfIsCoverDense _ _

omit [IsSepClosed K] in
set_option backward.isDefEq.respectTransparency false in
/-- A section of an étale morphism is an open immersion, by the étale diagonal. -/
theorem chart_openImmersion {T : (base K).Etale} (f : point K ⟶ T) :
    IsOpenImmersion f.left := by
  let h : (@IsOpenImmersion.{u}).HasOfPostcompProperty (@Etale.{u}) :=
    MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
      (fun X Y g hg ↦ by
        let : Etale g := hg
        exact inferInstanceAs (IsOpenImmersion (pullback.diagonal g)))
  apply h.of_postcomp f.left T.hom T.prop
  rw [MorphismProperty.Over.w f]
  exact inferInstanceAs (IsOpenImmersion (𝟙 (base K)))

omit [IsSepClosed K] in
theorem chart_range {T : (base K).Etale} (f : point K ⟶ T) :
    Set.range f.left = {f.left (closedPoint K)} := by
  change Set.range (show base K → T.left from f.left) = _
  exact Set.range_eq_singleton fun x ↦ congrArg _ (Subsingleton.elim x (default : base K))

omit [IsSepClosed K] in
set_option backward.isDefEq.respectTransparency false in
/-- Two geometric charts with the same point coincide over the base. -/
theorem chart_injective (T : (base K).Etale) :
    Function.Injective (fun (f : point K ⟶ T) ↦ f.left (closedPoint K)) := by
  intro f g h
  let := chart_openImmersion K g
  have efg : f.left (closedPoint K) = g.left (closedPoint K) := h
  have hrange : Set.range f.left ⊆ Set.range g.left := by
    rw [chart_range K f, chart_range K g, efg]
  let l := IsOpenImmersion.lift g.left f.left hrange
  have hl : l ≫ g.left = f.left := IsOpenImmersion.lift_fac _ _ _
  have e : l = 𝟙 (base K) := by
    have e₁ := congrArg (fun k ↦ k ≫ T.hom) hl
    rw [Category.assoc, MorphismProperty.Over.w g, MorphismProperty.Over.w f] at e₁
    change l ≫ 𝟙 (base K) = 𝟙 (base K) at e₁
    exact (Category.comp_id _).symm.trans e₁
  apply MorphismProperty.Over.Hom.ext
  rw [← hl, e]
  exact Category.id_comp _

def chartPointEquiv (T : (base K).Etale) : (point K ⟶ T) ≃ T.left :=
  Equiv.ofBijective _ ⟨chart_injective K T, exists_chart K T⟩

/-- The underlying space of every object on the small étale site is discrete. -/
theorem discrete (T : (base K).Etale) : DiscreteTopology T.left := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  obtain ⟨f, hf⟩ := exists_chart K T x
  let := chart_openImmersion K f
  rw [← hf, ← chart_range K f]
  exact f.left.isOpenEmbedding.isOpen_range

def pointComponentEquiv (T : (base K).Etale) : T.left ≃ ConnectedComponents T.left := by
  letI := discrete K T
  refine Equiv.ofBijective ConnectedComponents.mk ⟨?_, ConnectedComponents.surjective_coe⟩
  intro x y h
  have hm := ConnectedComponents.coe_eq_coe'.1 h
  simpa only [connectedComponent_eq_singleton, Set.mem_singleton_iff] using hm

/-- Sections on the point chart give the genuine connected components of the scheme. -/
def chartComponentEquiv (T : (base K).Etale) : (point K ⟶ T) ≃ ConnectedComponents T.left :=
  (chartPointEquiv K T).trans (pointComponentEquiv K T)

theorem chartComponentEquiv_apply {T : (base K).Etale} (f : point K ⟶ T) :
    chartComponentEquiv K T f = ConnectedComponents.mk (f.left (closedPoint K)) :=
  rfl

/-- The label map is induced by the actual map of étale schemes. -/
theorem chartComponentEquiv_natural {T U : (base K).Etale} (g : T ⟶ U)
    (f : point K ⟶ T) :
    chartComponentEquiv K U (f ≫ g) =
      g.left.continuous.connectedComponentsMap (chartComponentEquiv K T f) := by
  rw [chartComponentEquiv_apply, chartComponentEquiv_apply, Continuous.connectedComponentsMap_mk]
  rfl

end HigherToposTheory.HypercoverInitiality.GeometricPointEtale
