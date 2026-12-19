module

public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter2.CartesianEdges
import LeanFormalizations.Quasicategories.LeftAnodyneOvercategoryRestriction
import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace

/-!
# Attaching a positive-dimensional cell for a pointwise left Kan extension

In [HTT Lemma 4.3.2.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=300)
(April 2017, printed pp. 282–283), the link of a simplex `σ` along
`i : A ⟶ B` is the relative overcategory `B_{/σ} ×_B A`. Restriction to the
first vertex of `σ` is a trivial Kan fibration when `B` is a quasicategory.
For the absolute positive-dimensional extension step, one restricts the
chosen comma colimit at that vertex to the link and fills the actual joined
boundary. The construction keeps the whole joined boundary fixed.

The link restriction uses the overcategory comparison from
`Chapter2.LocallyCartesianCriterion`, with the pullback taken along an
arbitrary diagram shape. The boundary filler uses the same slice
transposition as `DiagramDecomposition.exists_concreteJoin_extension`.

For a full subcategory, the global existence proof still needs the
filtration by suffixes beginning at the first vertex outside the
subcategory. Its nondegenerate successor stages must be identified with
these pushouts using the canonical evaluation `linkEvaluation`, and its
degenerate successor inclusions must be shown to be categorical
equivalences. The relative extension over a categorical fibration is also
outside the scope of the cell fillers here.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories
  (boundaryFirstVertex isInitial_iff_boundary leftAnodyneExtensions
   rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne)

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

variable {A B S T : SSet.{u}}

/-- The actual link of the diagram `σ` relative to `i`. For a vertex this
is the comma simplicial set used to test a pointwise left Kan extension. -/
abbrev relativeLink (i : A ⟶ B) (σ : S ⟶ B) : SSet.{u} :=
  pullback (simplicialOvercategoryProjection σ) i

/-- Projection of a relative link to the original diagram shape. -/
abbrev linkProjection (i : A ⟶ B) (σ : S ⟶ B) : relativeLink i σ ⟶ A :=
  pullback.snd _ _

/-- Restriction of the diagram defining a link, over the same map `i`. -/
def linkRestrict (i : A ⟶ B) (σ : S ⟶ B) (k : T ⟶ S) :
    relativeLink i σ ⟶ relativeLink i (k ≫ σ) :=
  pullback.lift (pullback.fst _ _ ≫ simplicialOvercategoryRestrict k rfl)
    (linkProjection i σ) (by
      rw [Category.assoc, simplicialOvercategoryRestrict_projection, pullback.condition])

@[reassoc (attr := simp)]
theorem linkRestrict_fst (i : A ⟶ B) (σ : S ⟶ B) (k : T ⟶ S) :
    linkRestrict i σ k ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ simplicialOvercategoryRestrict k rfl :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem linkRestrict_projection (i : A ⟶ B) (σ : S ⟶ B) (k : T ⟶ S) :
    linkRestrict i σ k ≫ linkProjection i (k ≫ σ) = linkProjection i σ :=
  pullback.lift_snd _ _ _

/-- The map of links is the pullback of the overcategory restriction along
the first projection from the smaller link. -/
theorem linkRestrict_isPullback (i : A ⟶ B) (σ : S ⟶ B) (k : T ⟶ S) :
    IsPullback (pullback.fst (simplicialOvercategoryProjection σ) i)
      (linkRestrict i σ k) (simplicialOvercategoryRestrict k rfl)
      (pullback.fst (simplicialOvercategoryProjection (k ≫ σ)) i) := by
  have outer : IsPullback (linkRestrict i σ k ≫ linkProjection i (k ≫ σ))
      (pullback.fst (simplicialOvercategoryProjection σ) i) i
      (simplicialOvercategoryRestrict k rfl ≫ simplicialOvercategoryProjection (k ≫ σ)) := by
    rw [linkRestrict_projection, simplicialOvercategoryRestrict_projection]
    exact (IsPullback.of_hasPullback (simplicialOvercategoryProjection σ) i).flip
  exact (outer.of_right (linkRestrict_fst i σ k)
    (IsPullback.of_hasPullback (simplicialOvercategoryProjection (k ≫ σ)) i).flip).flip

/-- Restricting a relative link along a left-anodyne map in a quasicategory
is a trivial Kan fibration. The map `i` can be arbitrary. -/
theorem trivialKanFibrations_linkRestrict [B.Quasicategory]
    (i : A ⟶ B) (σ : S ⟶ B) (k : T ⟶ S) (hk : leftAnodyneExtensions k) :
    trivialKanFibrations (linkRestrict i σ k) := by
  have h := rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne k hk σ
  rw [SSet.rlp_monomorphisms] at h
  apply trivialKanFibrations.of_isPullback (linkRestrict_isPullback i σ k)
  exact (trivialKanFibrations.arrow_mk_iso_iff
    (Arrow.isoMk (simplicialOvercategoryIsoShared σ) (simplicialOvercategoryIsoShared (k ≫ σ))
      (simplicialOvercategoryRestrict_isoShared k σ).symm)).2 h

/-- Canonical evaluation on the cell `relativeLink i σ ⋆ S`. -/
def linkEvaluation (i : A ⟶ B) (σ : S ⟶ B) :
    simplicialJoin (relativeLink i σ) S ⟶ B :=
  (simplicialOvercategoryHomEquiv σ _ (pullback.fst _ _)).val

@[reassoc (attr := simp)]
theorem linkEvaluation_inl (i : A ⟶ B) (σ : S ⟶ B) :
    simplicialJoinInl _ _ ≫ linkEvaluation i σ = linkProjection i σ ≫ i := by
  rw [linkEvaluation, ← simplicialOvercategoryProjection_homEquiv, pullback.condition]

@[reassoc (attr := simp)]
theorem linkEvaluation_inr (i : A ⟶ B) (σ : S ⟶ B) :
    simplicialJoinInr _ _ ≫ linkEvaluation i σ = σ :=
  (simplicialOvercategoryHomEquiv σ _ (pullback.fst _ _)).property

/-- On a simplicial probe of the link, cell evaluation is its classified
join map. -/
theorem linkEvaluation_on_probe (i : A ⟶ B) (σ : S ⟶ B)
    (x : T ⟶ relativeLink i σ) :
    simplicialJoinBifunctor.map (x ×ₘ 𝟙 S) ≫ linkEvaluation i σ =
      (simplicialOvercategoryHomEquiv σ T (x ≫ pullback.fst _ _)).val := by
  rw [linkEvaluation, simplicialOvercategoryHomEquiv_naturality]

/-- Restricting the right factor of a cell agrees with first restricting its
link and then evaluating the smaller cell. -/
theorem linkEvaluation_restrict (i : A ⟶ B) (σ : S ⟶ B) (k : T ⟶ S) :
    simplicialJoinBifunctor.map (𝟙 (relativeLink i σ) ×ₘ k) ≫ linkEvaluation i σ =
      simplicialJoinBifunctor.map (linkRestrict i σ k ×ₘ 𝟙 T) ≫ linkEvaluation i (k ≫ σ) := by
  rw [linkEvaluation, ← simplicialOvercategoryHomEquiv_restrict k rfl,
    linkEvaluation, ← simplicialOvercategoryHomEquiv_naturality, linkRestrict_fst]

/-- The initial vertex of a standard simplex. -/
abbrev firstVertex (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)

theorem leftAnodyneExtensions_firstVertex (n : ℕ) :
    leftAnodyneExtensions (firstVertex.{u} n) :=
  LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialVertex n

/-- The actual link of a simplex maps cofinally to the comma simplicial set
at its initial vertex. -/
theorem isCofinal_linkRestrict_firstVertex [B.Quasicategory]
    (i : A ⟶ B) {n : ℕ} (σ : (Δ[n] : SSet.{u}) ⟶ B) :
    IsCofinal (linkRestrict i σ (firstVertex n)) :=
  isCofinal_of_trivialKanFibrations
    (trivialKanFibrations_linkRestrict i σ _ (leftAnodyneExtensions_firstVertex n))

/-- Cofinal restriction preserves a colimit diagram in the literal join
presentation. -/
theorem isColimitDiagram_restrict_left {L K C : SSet.{u}} [C.Quasicategory]
    {v : L ⟶ K} (hv : IsCofinal v) {c : simplicialJoin K Δ[0] ⟶ C}
    (hc : IsColimitDiagram c) :
    IsColimitDiagram (simplicialJoinBifunctor.map (v ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c) := by
  exact (isColimitDiagram_restrict_iff hv c).1 hc

/-- The first vertex of the boundary of a positive-dimensional simplex. -/
abbrev boundaryFirstVertexMap (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
  SSet.yonedaEquiv.symm (boundaryFirstVertex n)

/-- The selected boundary vertex is the initial vertex of the simplex. -/
theorem boundaryFirstVertexMap_ι (n : ℕ) :
    boundaryFirstVertexMap.{u} n ≫ (SSet.boundary (n + 1)).ι = firstVertex (n + 1) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_map]
  exact SSet.stdSimplex.ext _ _ fun _ ↦ rfl

private theorem exists_join_boundary_extension {L C : SSet.{u}} (n : ℕ)
    {c : simplicialJoin L Δ[0] ⟶ C} (hc : IsColimitDiagram c)
    (b : simplicialJoin L (∂Δ[n + 1] : SSet.{u}) ⟶ C) (hfirst :
      simplicialJoinBifunctor.map (𝟙 L ×ₘ boundaryFirstVertexMap n) ≫ b = c) :
    ∃ g : simplicialJoin L Δ[n + 1] ⟶ C,
      simplicialJoinBifunctor.map (𝟙 L ×ₘ (SSet.boundary (n + 1)).ι) ≫ g = b := by
  let p := simplicialJoinInl L Δ[0] ≫ c
  have hb : simplicialJoinInl L _ ≫ b = p := by
    dsimp only [p]
    rw [← hfirst, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
  let e := simplicialUndercategoryHomEquiv p (∂Δ[n + 1] : SSet.{u})
  let β := e.symm ⟨b, hb⟩
  have hβ : (e β).val = b := by simp only [β, Equiv.apply_symm_apply]
  have hv : β.app (op ⦋0⦌) (boundaryFirstVertex n) =
      (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩ := by
    rw [simplicialUndercategoryVertexEquiv_symm_apply, ← Equiv.symm_apply_eq,
      ← SSet.yonedaEquiv_symm_comp, Equiv.eq_symm_apply]
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, hβ, hfirst]
  obtain ⟨γ, hγ⟩ := isInitial_iff_boundary.1 hc n β hv
  refine ⟨(simplicialUndercategoryHomEquiv p _ γ).val, ?_⟩
  rw [← simplicialUndercategoryHomEquiv_naturality, hγ, hβ]

/-- A vertex is attached by gluing its chosen comma cone to the previous
stage along the original diagram factor. At this step the entire new cone
can be prescribed. -/
theorem exists_linkVertexPushoutExtension {W C : SSet.{u}}
    (i : A ⟶ B) (F : A ⟶ C) (v : (Δ[0] : SSet.{u}) ⟶ B)
    (attach : simplicialJoin (relativeLink i v) (∂Δ[0] : SSet.{u}) ⟶ W)
    (G : W ⟶ C) (hprev : simplicialJoinInl _ _ ≫ attach ≫ G = linkProjection i v ≫ F)
    (c : simplicialJoin (relativeLink i v) Δ[0] ⟶ C)
    (hcF : simplicialJoinInl _ _ ≫ c = linkProjection i v ≫ F) :
    ∃ G' : pushout attach (simplicialJoinBifunctor.map (𝟙 _ ×ₘ (SSet.boundary 0).ι)) ⟶ C,
      pushout.inl _ _ ≫ G' = G ∧ pushout.inr _ _ ≫ G' = c := by
  have hE : IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [SSet.boundary_zero]
    exact SSet.Subcomplex.isInitialBot
  let e := simplicialJoinRightUnitIso hE (relativeLink i v)
  have he : e.hom = simplicialJoinInl (relativeLink i v) (∂Δ[0] : SSet.{u}) :=
    simplicialJoinRightUnitIso_hom hE _
  have h : attach ≫ G = simplicialJoinBifunctor.map (𝟙 _ ×ₘ (SSet.boundary 0).ι) ≫ c := by
    rw [← cancel_epi e.hom, he, hprev, ← Category.assoc,
      simplicialJoinInl_naturality, Category.id_comp, hcF]
  exact ⟨pushout.desc G c h, pushout.inl_desc _ _ _, pushout.inr_desc _ _ _⟩

/-- The boundary of an attached cell includes into its full join. -/
abbrev linkCellBoundary (i : A ⟶ B) (n : ℕ) (σ : (Δ[n + 1] : SSet.{u}) ⟶ B) :
    simplicialJoin (relativeLink i σ) (∂Δ[n + 1] : SSet.{u}) ⟶
      simplicialJoin (relativeLink i σ) Δ[n + 1] :=
  simplicialJoinBifunctor.map (𝟙 _ ×ₘ (SSet.boundary (n + 1)).ι)

/-- **Positive-dimensional cell step of HTT Lemma 4.3.2.13**, for an absolute
left Kan extension. If the map on the joined boundary agrees at the first
vertex with the restriction of the specified comma colimit, it extends over
the cell, keeping both the joined boundary and the original diagram fixed. -/
theorem exists_linkCellExtension {C : SSet.{u}} [B.Quasicategory] [C.Quasicategory]
    (i : A ⟶ B) (F : A ⟶ C) (n : ℕ) (σ : (Δ[n + 1] : SSet.{u}) ⟶ B)
    (c : simplicialJoin (relativeLink i (firstVertex (n + 1) ≫ σ)) Δ[0] ⟶ C)
    (hc : IsColimitDiagram c)
    (hcF : simplicialJoinInl _ _ ≫ c = linkProjection i (firstVertex (n + 1) ≫ σ) ≫ F)
    (b : simplicialJoin (relativeLink i σ) (∂Δ[n + 1] : SSet.{u}) ⟶ C)
    (hfirst : simplicialJoinBifunctor.map (𝟙 _ ×ₘ boundaryFirstVertexMap n) ≫ b =
      simplicialJoinBifunctor.map (linkRestrict i σ (firstVertex (n + 1)) ×ₘ 𝟙 _) ≫ c) :
    ∃ g : simplicialJoin (relativeLink i σ) Δ[n + 1] ⟶ C,
      linkCellBoundary i n σ ≫ g = b ∧
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ firstVertex (n + 1)) ≫ g =
        simplicialJoinBifunctor.map (linkRestrict i σ (firstVertex (n + 1)) ×ₘ 𝟙 _) ≫ c ∧
      simplicialJoinInl _ _ ≫ g = linkProjection i σ ≫ F := by
  let r := linkRestrict i σ (firstVertex (n + 1))
  let c' := simplicialJoinBifunctor.map (r ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c
  have hc' : IsColimitDiagram c' :=
    isColimitDiagram_restrict_left (isCofinal_linkRestrict_firstVertex i σ) hc
  obtain ⟨g, hg⟩ := exists_join_boundary_extension n hc' b hfirst
  have hvg : simplicialJoinBifunctor.map (𝟙 _ ×ₘ firstVertex (n + 1)) ≫ g = c' := by
    calc
      _ = simplicialJoinBifunctor.map (𝟙 _ ×ₘ boundaryFirstVertexMap n) ≫
          simplicialJoinBifunctor.map (𝟙 _ ×ₘ (SSet.boundary (n + 1)).ι) ≫ g := by
        rw [← Category.assoc, ← Functor.map_comp, prod_comp]
        simp only [Category.id_comp, boundaryFirstVertexMap_ι]
      _ = c' := by rw [hg, hfirst]
  refine ⟨g, hg, hvg, ?_⟩
  have h₁ : simplicialJoinInl (relativeLink i σ) Δ[0] ≫
      simplicialJoinBifunctor.map (𝟙 (relativeLink i σ) ×ₘ firstVertex (n + 1)) =
      simplicialJoinInl (relativeLink i σ) Δ[n + 1] := by
    rw [simplicialJoinInl_naturality, Category.id_comp]
  rw [← h₁, Category.assoc, hvg]
  dsimp only [c']
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hcF]
  exact linkRestrict_projection_assoc i σ (firstVertex (n + 1)) F

/-- Attach the cell by its actual joined boundary. The extension agrees
strictly on the previous stage, on the original-diagram factor of the cell,
and on the restriction of the specified comma colimit at the first vertex. -/
theorem exists_linkCellPushoutExtension {W C : SSet.{u}}
    [B.Quasicategory] [C.Quasicategory]
    (i : A ⟶ B) (F : A ⟶ C) (n : ℕ) (σ : (Δ[n + 1] : SSet.{u}) ⟶ B)
    (attach : simplicialJoin (relativeLink i σ) (∂Δ[n + 1] : SSet.{u}) ⟶ W)
    (G : W ⟶ C)
    (c : simplicialJoin (relativeLink i (firstVertex (n + 1) ≫ σ)) Δ[0] ⟶ C)
    (hc : IsColimitDiagram c)
    (hcF : simplicialJoinInl _ _ ≫ c = linkProjection i (firstVertex (n + 1) ≫ σ) ≫ F)
    (hfirst : simplicialJoinBifunctor.map (𝟙 _ ×ₘ boundaryFirstVertexMap n) ≫ attach ≫ G =
      simplicialJoinBifunctor.map (linkRestrict i σ (firstVertex (n + 1)) ×ₘ 𝟙 _) ≫ c) :
    ∃ G' : pushout attach (linkCellBoundary i n σ) ⟶ C,
      pushout.inl _ _ ≫ G' = G ∧
      simplicialJoinInl _ _ ≫ pushout.inr _ _ ≫ G' = linkProjection i σ ≫ F ∧
      simplicialJoinBifunctor.map (𝟙 _ ×ₘ firstVertex (n + 1)) ≫ pushout.inr _ _ ≫ G' =
        simplicialJoinBifunctor.map (linkRestrict i σ (firstVertex (n + 1)) ×ₘ 𝟙 _) ≫ c := by
  obtain ⟨g, hg, hvg, hl⟩ := exists_linkCellExtension i F n σ c hc hcF (attach ≫ G) hfirst
  exact ⟨pushout.desc G g hg.symm, pushout.inl_desc _ _ _,
    by rw [pushout.inr_desc, hl], by rw [pushout.inr_desc, hvg]⟩

end

end HigherToposTheory.PointwiseKanExtension
