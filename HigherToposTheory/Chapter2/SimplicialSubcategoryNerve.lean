module

public import HigherToposTheory.Chapter2.CoherentNerveEdge

/-!
# Simplicial subcategories cut out by objects and vertices, and their nerves

For a simplicial category `C`, a predicate `P` on objects and a predicate `R` on the vertices of
the mapping simplicial sets, closed under identities and composition, `simplicialSubcategory P R`
is the simplicial subcategory on the objects satisfying `P` whose mapping simplicial sets are
spanned by the vertices satisfying `R`. Its simplicial nerve is the subcategory of the nerve of
`C` (HTT §1.2.11) spanned by the vertices satisfying `P` and the edges whose enriched vertex
satisfies `R` (`range_simplicialNerve_simplicialSubcategoryInclusion`,
`simplicialSubcategoryNerveIso`).
-/

public section

open CategoryTheory EnrichedCategory Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem sset_map_map_apply {X : SSet.{u}} {n m k : SimplexCategoryᵒᵖ} (α : n ⟶ m)
    (β : m ⟶ k) (σ : X.obj n) : X.map β (X.map α σ) = X.map (α ≫ β) σ := by
  rw [CategoryTheory.Functor.map_comp]; rfl

private theorem sset_map_id_apply {X : SSet.{u}} {n : SimplexCategoryᵒᵖ} (σ : X.obj n) :
    X.map (𝟙 n) σ = σ := by
  rw [CategoryTheory.Functor.map_id]; rfl

/-- The subcomplex of a simplicial set consisting of the simplices all of whose vertices
satisfy `R`. -/
@[expose] def vertexSpannedSubcomplex {X : SSet.{u}} (R : X _⦋0⦌ → Prop) : X.Subcomplex where
  obj n := { σ | ∀ i : ⦋0⦌ ⟶ n.unop, R (X.map i.op σ) }
  map {n m} α σ hσ i := by
    have h := hσ (i ≫ α.unop)
    rwa [op_comp, Quiver.Hom.op_unop, ← sset_map_map_apply] at h

theorem mem_vertexSpannedSubcomplex_zero_iff {X : SSet.{u}} (R : X _⦋0⦌ → Prop)
    (x : X _⦋0⦌) : x ∈ (vertexSpannedSubcomplex R).obj (op ⦋0⦌) ↔ R x := by
  constructor
  · intro h
    have hx := h (𝟙 _)
    rwa [op_id, sset_map_id_apply] at hx
  · intro hx i
    rwa [Subsingleton.elim i (𝟙 _), op_id, sset_map_id_apply]

/-- A map lands in the vertex-spanned subcomplex exactly when it sends vertices to vertices
satisfying `R`. -/
theorem range_le_vertexSpannedSubcomplex_iff {T X : SSet.{u}} (R : X _⦋0⦌ → Prop) (f : T ⟶ X) :
    Subcomplex.range f ≤ vertexSpannedSubcomplex R ↔ ∀ t : T _⦋0⦌, R (f.app _ t) := by
  constructor
  · intro h t
    exact (mem_vertexSpannedSubcomplex_zero_iff R _).1 (h _ ⟨t, rfl⟩)
  · rintro h n _ ⟨τ, rfl⟩ i
    have hnat : X.map i.op (f.app n τ) = f.app _ (T.map i.op τ) :=
      (ConcreteCategory.congr_hom (f.naturality i.op) τ).symm
    rw [hnat]
    exact h _

private theorem comp_tensorHom_sset {A B D E F : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D)
    (k : E ⟶ F) : (f ≫ g) ⊗ₘ k = (f ⊗ₘ k) ≫ (g ▷ F) := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]

private theorem tensorHom_comp_sset {A B D E F : SSet.{u}} (f : A ⟶ B) (g : D ⟶ E)
    (k : E ⟶ F) : f ⊗ₘ (g ≫ k) = (f ⊗ₘ g) ≫ (B ◁ k) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

variable {C : SmallSimplicialCategory.{u}}

/-- The vertex of `C(x, x)` given by the identity. -/
abbrev idVertex (x : C) : (x ⟶[SSet.{u}] x) _⦋0⦌ := SSet.unitHomEquiv _ (eId SSet.{u} x)

/-- The composite of two vertices of mapping simplicial sets. -/
abbrev compVertex {x y z : C} (f : (x ⟶[SSet.{u}] y) _⦋0⦌) (g : (y ⟶[SSet.{u}] z) _⦋0⦌) :
    (x ⟶[SSet.{u}] z) _⦋0⦌ :=
  (eComp SSet.{u} x y z).app (op ⦋0⦌) (f, g)

/-- Closure of a predicate on the vertices of the mapping simplicial sets under identities and
composition, on the objects satisfying `P`. -/
structure IsSimplicialSubcategoryData (P : C → Prop)
    (R : ∀ x y : C, (x ⟶[SSet.{u}] y) _⦋0⦌ → Prop) : Prop where
  id : ∀ x, P x → R x x (idVertex x)
  comp : ∀ {x y z : C}, P x → P y → P z → ∀ (f : (x ⟶[SSet.{u}] y) _⦋0⦌)
    (g : (y ⟶[SSet.{u}] z) _⦋0⦌), R x y f → R y z g → R x z (compVertex f g)

variable {P : C → Prop} {R : ∀ x y : C, (x ⟶[SSet.{u}] y) _⦋0⦌ → Prop}

namespace IsSimplicialSubcategoryData

variable (h : IsSimplicialSubcategoryData P R)
include h

theorem range_eId_le (x : {x : C // P x}) :
    Subcomplex.range (eId SSet.{u} x.1) ≤ vertexSpannedSubcomplex (R x.1 x.1) := by
  rw [range_le_vertexSpannedSubcomplex_iff]
  intro t
  exact h.id x.1 x.2

theorem range_eComp_le (x y z : {x : C // P x}) :
    Subcomplex.range (((vertexSpannedSubcomplex (R x.1 y.1)).ι ⊗ₘ
      (vertexSpannedSubcomplex (R y.1 z.1)).ι) ≫ eComp SSet.{u} x.1 y.1 z.1) ≤
        vertexSpannedSubcomplex (R x.1 z.1) := by
  rw [range_le_vertexSpannedSubcomplex_iff]
  rintro ⟨f, g⟩
  exact h.comp x.2 y.2 z.2 f.1 g.1 ((mem_vertexSpannedSubcomplex_zero_iff _ _).1 f.2)
    ((mem_vertexSpannedSubcomplex_zero_iff _ _).1 g.2)

/-- **Simplicial subcategory.** The simplicial category on the objects satisfying `P` whose
mapping simplicial sets are spanned by the vertices satisfying `R`. -/
@[expose] def simplicialSubcategory : SmallSimplicialCategory.{u} :=
  letI : EnrichedCategory SSet.{u} {x : C // P x} :=
    { Hom x y := (vertexSpannedSubcomplex (R x.1 y.1) : SSet.{u})
      id x := Subcomplex.lift _ (h.range_eId_le x)
      comp x y z := Subcomplex.lift _ (h.range_eComp_le x y z)
      id_comp x y := by
        rw [← cancel_mono (vertexSpannedSubcomplex (R x.1 y.1)).ι]
        simp only [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
        rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Subcomplex.lift_ι, Category.id_comp,
          tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc, e_id_comp,
          Category.comp_id]
      comp_id x y := by
        rw [← cancel_mono (vertexSpannedSubcomplex (R x.1 y.1)).ι]
        simp only [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
        rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Subcomplex.lift_ι, Category.id_comp,
          tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc, e_comp_id,
          Category.comp_id]
      assoc w x y z := by
        rw [← cancel_mono (vertexSpannedSubcomplex (R w.1 z.1)).ι]
        simp only [Category.assoc, Subcomplex.lift_ι]
        rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Subcomplex.lift_ι, Category.id_comp,
          ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Subcomplex.lift_ι, Category.id_comp]
        rw [comp_tensorHom_sset, tensorHom_comp_sset, Category.assoc, Category.assoc,
          ← associator_inv_naturality_assoc, e_assoc] }
  EnrichedCat.of SSet.{u} {x : C // P x}

/-- The inclusion of the simplicial subcategory. -/
@[expose] def simplicialSubcategoryInclusion : h.simplicialSubcategory ⟶ C where
  obj x := x.1
  map x y := (vertexSpannedSubcomplex (R x.1 y.1)).ι
  map_id x := Subcomplex.lift_ι _ (h.range_eId_le x)
  map_comp x y z := Subcomplex.lift_ι _ (h.range_eComp_le x y z)

end IsSimplicialSubcategoryData

/-! ### The subcategory of the nerve -/

/-- An edge of the simplicial nerve satisfies `R` if its enriched vertex does, for any
presentation with prescribed endpoints. -/
@[expose] def NerveEdgeSatisfies (R : ∀ x y : C, (x ⟶[SSet.{u}] y) _⦋0⦌ → Prop)
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj C) : Prop :=
  ∀ (x y : C) (f : CoherentNerveEdge x y), f.val = e → R x y (coherentNerveEdgeEquiv x y f)

theorem nerveEdgeSatisfies_iff {x y : C} (f : CoherentNerveEdge x y) :
    NerveEdgeSatisfies R f.val ↔ R x y (coherentNerveEdgeEquiv x y f) := by
  refine ⟨fun h ↦ h x y f rfl, fun h x' y' f' hf' ↦ ?_⟩
  have hx : x' = x := f'.property.1.symm.trans (hf' ▸ f.property.1)
  have hy : y' = y := f'.property.2.symm.trans (hf' ▸ f.property.2)
  subst hx hy
  rwa [Subtype.ext hf']

/-- The subcomplex of the simplicial nerve of `C` of simplices whose vertices satisfy `P` and
whose edges satisfy `R` (HTT §1.2.11). -/
@[expose] def nerveSubcategory (P : C → Prop) (R : ∀ x y : C, (x ⟶[SSet.{u}] y) _⦋0⦌ → Prop) :
    (simplicialNerveFunctor.obj C).Subcomplex where
  obj n := { σ |
    (∀ i : ⦋0⦌ ⟶ n.unop,
      P (coherentNerveVertexEquiv C ((simplicialNerveFunctor.obj C).map i.op σ))) ∧
    (∀ θ : ⦋1⦌ ⟶ n.unop,
      NerveEdgeSatisfies R (SSet.yonedaEquiv.symm ((simplicialNerveFunctor.obj C).map θ.op σ))) }
  map {n m} α σ hσ := by
    refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
    · have h := hσ.1 (i ≫ α.unop)
      rwa [op_comp, Quiver.Hom.op_unop, ← sset_map_map_apply] at h
    · have h := hσ.2 (θ ≫ α.unop)
      rwa [op_comp, Quiver.Hom.op_unop, ← sset_map_map_apply] at h

/-! ### Vertices of the hom simplicial sets of the thickening -/

section Thickening

variable {n : ℕ}

/-- The thickened standard simplex `𝔈[Δⁿ]`. -/
abbrev thickenedSimplex (n : ℕ) : SmallSimplicialCategory.{u} := cosimplicialThickening.{u}.obj ⦋n⦌

/-- The object `a` of the thickened standard simplex. -/
abbrev thickObj (a : Fin (n + 1)) : thickenedSimplex.{u} n := SimplicialThickening.mk (ULift.up a)

private theorem thick_comp_vertex {i j k : SimplicialThickening (ULift.{u} (Fin (n + 1)))}
    (p : i ⟶ j) (q : j ⟶ k) :
    compVertex (C := thickenedSimplex.{u} n) (x := i) (y := j) (z := k)
      (nerveEquiv.symm p) (nerveEquiv.symm q) = nerveEquiv.symm (p ≫ q) := by
  rfl

private theorem thick_id_vertex (i : thickenedSimplex.{u} n) (p : SimplicialThickening.Path i.as i.as) :
    nerveEquiv.symm p = idVertex (C := thickenedSimplex.{u} n) i := by
  apply nerveEquiv.injective
  exact Subsingleton.elim _ _

private theorem functor_compVertex (σ : (thickenedSimplex.{u} n) ⟶ C) {i j k : thickenedSimplex.{u} n}
    (s : (i ⟶[SSet.{u}] j) _⦋0⦌) (t : (j ⟶[SSet.{u}] k) _⦋0⦌) :
    (σ.map i k).app _ (compVertex s t) =
      compVertex ((σ.map i j).app _ s) ((σ.map j k).app _ t) :=
  congrArg (fun φ ↦ φ.app (op ⦋0⦌)
    (show ((i ⟶[SSet.{u}] j) ⊗ (j ⟶[SSet.{u}] k)) _⦋0⦌ from (s, t))) (σ.map_comp i j k)

private theorem functor_idVertex (σ : (thickenedSimplex.{u} n) ⟶ C) (i : thickenedSimplex.{u} n) :
    (σ.map i i).app _ (idVertex i) = idVertex (σ.obj i) := by
  change (SSet.unitHomEquiv _) (eId SSet.{u} i ≫ σ.map i i) = _
  rw [σ.map_id]

private theorem exists_path_decomp {J : Type u} [LinearOrder J] [Finite J] {a b : J}
    (p : SimplicialThickening.Path a b) (hab : a < b) :
    ∃ (m : J) (ham : a < m) (q : SimplicialThickening.Path m b),
      p = (show SimplicialThickening.mk a ⟶ SimplicialThickening.mk m from
          thickeningEndpointPath a m ham.le) ≫
        (show SimplicialThickening.mk m ⟶ SimplicialThickening.mk b from q) := by
  let S : Set J := {k | k ∈ p.I ∧ a < k}
  have hne : S.Nonempty := ⟨b, p.right, hab⟩
  let m := wellFounded_lt.min S hne
  have hm : m ∈ S := wellFounded_lt.min_mem S hne
  refine ⟨m, hm.2, ⟨p.I ∩ Set.Ici m, ⟨hm.1, le_rfl⟩, ⟨p.right, p.le_right m hm.1⟩,
    fun k hk ↦ hk.2, fun k hk ↦ p.le_right k hk.1⟩, ?_⟩
  apply SimplicialThickening.Path.ext
  change p.I = ({a, m} : Set J) ∪ (p.I ∩ Set.Ici m)
  ext k
  constructor
  · intro hk
    rcases (p.left_le k hk).eq_or_lt with rfl | hak
    · exact Or.inl (Set.mem_insert _ _)
    · exact Or.inr ⟨hk, not_lt.1 (wellFounded_lt.not_lt_min S ⟨hk, hak⟩)⟩
  · rintro (hk | hk)
    · rcases Set.mem_insert_iff.1 hk with rfl | hk
      · exact p.left
      · rw [Set.mem_singleton_iff.1 hk]; exact hm.1
    · exact hk.1

/-- The object `a` of the thickened standard simplex. -/
abbrev thickenedSimplexObj (n : ℕ) (a : ULift.{u} (Fin (n + 1))) : thickenedSimplex.{u} n :=
  SimplicialThickening.mk a

/-- An edge of the nerve presented by an enriched functor `F` from the thickened interval has the
image of the interval path as its enriched vertex. -/
theorem coherentNerveEdgeEquiv_of_eq (e : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj C)
    (F : thickenedSimplex.{u} 1 ⟶ C) (he : SSet.yonedaEquiv e = F) :
    ∃ f : CoherentNerveEdge (F.obj coherentIntervalSource) (F.obj coherentIntervalTarget),
      f.val = e ∧ coherentNerveEdgeEquiv _ _ f =
        (F.map coherentIntervalSource coherentIntervalTarget).app (op ⦋0⦌)
          (SSet.unitHomEquiv _ (SimplicialThickening.pathVertex
            (i := coherentIntervalSource.{u}) (j := coherentIntervalTarget) (by decide))) := by
  subst he
  refine ⟨⟨e, coherentNerveEdge_source e, coherentNerveEdge_target e⟩, rfl, ?_⟩
  rw [coherentNerveEdgeEquiv_apply]
  simp only [homMap, eqToHom_refl, Category.comp_id, coherentIntervalPathIso_hom]
  rfl

/-- The enriched vertex of an edge of an `n`-simplex of the nerve is the image of the endpoint
path. -/
theorem exists_coherentNerveEdge_of_simplex {n : ℕ} (σ : thickenedSimplex.{u} n ⟶ C)
    (θ : ⦋1⦌ ⟶ ⦋n⦌) :
    ∃ f : CoherentNerveEdge (σ.obj (thickenedSimplexObj n (ULift.up (θ.toOrderHom 0))))
        (σ.obj (thickenedSimplexObj n (ULift.up (θ.toOrderHom 1)))),
      f.val = SSet.yonedaEquiv.symm ((simplicialNerveFunctor.obj C).map θ.op σ) ∧
      coherentNerveEdgeEquiv _ _ f =
        (σ.map (thickenedSimplexObj n (ULift.up (θ.toOrderHom 0))) (thickenedSimplexObj n (ULift.up (θ.toOrderHom 1)))).app (op ⦋0⦌)
          (nerveEquiv.symm (thickeningEndpointPath (ULift.up (θ.toOrderHom 0))
            (ULift.up (θ.toOrderHom 1)) (θ.toOrderHom.monotone (by decide)))) := by
  let e := SSet.yonedaEquiv.symm ((simplicialNerveFunctor.obj C).map θ.op σ)
  obtain ⟨f, hfv, hf⟩ := coherentNerveEdgeEquiv_of_eq e _ (Equiv.apply_symm_apply _ _)
  refine ⟨f, hfv, hf.trans ?_⟩
  have hsub : Subsingleton (SimplicialThickening.Path (ULift.up.{u} (0 : Fin 2)) (ULift.up 1)) :=
    SimplicialThickening.Path.subsingleton_of_forall_not_lt fun ⟨i⟩ h₀ h₁ ↦ by
      exact (show ∀ i : Fin 2, 0 < i → ¬ i < 1 by decide) i h₀ h₁
  have hp : SSet.unitHomEquiv _ (SimplicialThickening.pathVertex
      (i := coherentIntervalSource.{u}) (j := coherentIntervalTarget) (by decide)) =
      nerveEquiv.symm (thickeningEndpointPath (ULift.up.{u} (0 : Fin 2)) (ULift.up 1)
        (by decide)) :=
    nerveEquiv.injective (Subsingleton.elim _ _)
  have hθ := thickeningFunctor_endpointVertex θ.toOrderHom.uliftMap (ULift.up.{u} (0 : Fin 2))
    (ULift.up 1) (by decide)
  change (σ.map _ _).app _ (((SimplicialThickening.functor θ.toOrderHom.uliftMap).map
    coherentIntervalSource coherentIntervalTarget).app _ (SSet.unitHomEquiv _
      (SimplicialThickening.pathVertex (i := coherentIntervalSource.{u})
        (j := coherentIntervalTarget) (by decide)))) = _
  rw [hp, hθ]
  rfl

variable {P : C → Prop} {R : ∀ x y : C, (x ⟶[SSet.{u}] y) _⦋0⦌ → Prop}

/-- The vertices of an `n`-simplex of `nerveSubcategory P R` satisfy `P`. -/
theorem nerveSubcategory_obj {n : ℕ} {σ : thickenedSimplex.{u} n ⟶ C}
    (hσ : σ ∈ (nerveSubcategory P R).obj (op ⦋n⦌)) (a : ULift.{u} (Fin (n + 1))) :
    P (σ.obj (thickenedSimplexObj n a)) := by
  have h := hσ.1 (SimplexCategory.const ⦋0⦌ ⦋n⦌ a.down)
  rwa [coherentNerveVertexEquiv_eval] at h

/-- The endpoint paths of an `n`-simplex of `nerveSubcategory P R` satisfy `R`. -/
theorem nerveSubcategory_endpoint {n : ℕ} {σ : thickenedSimplex.{u} n ⟶ C}
    (hσ : σ ∈ (nerveSubcategory P R).obj (op ⦋n⦌)) (a b : Fin (n + 1)) (hab : a ≤ b) :
    R _ _ ((σ.map (thickenedSimplexObj n (ULift.up a)) (thickenedSimplexObj n (ULift.up b))).app
      (op ⦋0⦌) (nerveEquiv.symm (thickeningEndpointPath (ULift.up a) (ULift.up b) hab))) := by
  obtain ⟨f, hfv, hf⟩ := exists_coherentNerveEdge_of_simplex σ (SimplexCategory.mkOfLe a b hab)
  have h := hσ.2 (SimplexCategory.mkOfLe a b hab)
  rw [← hfv, nerveEdgeSatisfies_iff, hf] at h
  exact h

/-- Every vertex of a hom simplicial set of an `n`-simplex of `nerveSubcategory P R` satisfies
`R`, when `R` is closed under identities and composition: every path factors through endpoint
paths. -/
theorem nerveSubcategory_vertex (hR : IsSimplicialSubcategoryData P R) {n : ℕ}
    {σ : thickenedSimplex.{u} n ⟶ C} (hσ : σ ∈ (nerveSubcategory P R).obj (op ⦋n⦌))
    (a : ULift.{u} (Fin (n + 1))) :
    ∀ (b : ULift.{u} (Fin (n + 1))) (p : SimplicialThickening.Path a b),
      R _ _ ((σ.map (thickenedSimplexObj n a) (thickenedSimplexObj n b)).app (op ⦋0⦌)
        (nerveEquiv.symm p)) := by
  refine WellFoundedGT.induction (motive := fun a ↦ ∀ (b : ULift.{u} (Fin (n + 1)))
    (p : SimplicialThickening.Path a b),
      R _ _ ((σ.map (thickenedSimplexObj n a) (thickenedSimplexObj n b)).app (op ⦋0⦌)
        (nerveEquiv.symm p))) a ?_
  intro a ih b p
  rcases p.le.eq_or_lt with rfl | hab
  · rw [thick_id_vertex (thickenedSimplexObj n a) p, functor_idVertex]
    exact hR.id _ (nerveSubcategory_obj hσ a)
  · obtain ⟨m, ham, q, rfl⟩ := exists_path_decomp p hab
    rw [← thick_comp_vertex]
    refine (congrArg (R _ _) (functor_compVertex σ _ _)).mpr ?_
    exact hR.comp (nerveSubcategory_obj hσ a) (nerveSubcategory_obj hσ m)
      (nerveSubcategory_obj hσ b) _ _
      (nerveSubcategory_endpoint hσ a.down m.down ham.le) (ih m ham b q)

end Thickening

/-! ### The nerve of the simplicial subcategory -/

namespace IsSimplicialSubcategoryData

variable (h : IsSimplicialSubcategoryData P R)

instance (x y : h.simplicialSubcategory) : Mono (h.simplicialSubcategoryInclusion.map x y) :=
  inferInstanceAs (Mono (vertexSpannedSubcomplex (R x.1 y.1)).ι)

/-- Enriched functors into the simplicial subcategory are determined by their composites with
the inclusion. -/
theorem comp_inclusion_injective {D : SmallSimplicialCategory.{u}} :
    Function.Injective fun τ : D ⟶ h.simplicialSubcategory ↦ τ ≫ h.simplicialSubcategoryInclusion := by
  intro τ τ' hτ
  have hobj : ∀ a, τ.obj a = τ'.obj a := fun a ↦
    Subtype.ext (congrArg (fun G : D ⟶ C ↦ G.obj a) hτ)
  obtain ⟨o, m, mi, mc⟩ := τ
  obtain ⟨o', m', mi', mc'⟩ := τ'
  obtain rfl : o = o' := funext hobj
  have hm : m = m' := by
    funext a b
    have hh := congr_arg_heq (fun G : D ⟶ C ↦ G.map a b) hτ
    exact (cancel_mono (h.simplicialSubcategoryInclusion.map (o a) (o b))).1 (eq_of_heq hh)
  subst hm
  rfl

instance : Mono (simplicialNerveFunctor.map h.simplicialSubcategoryInclusion) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  exact h.comp_inclusion_injective

private theorem lift_tensorHom_ι {A B X Y : SSet.{u}} {S : X.Subcomplex} {T : Y.Subcomplex}
    (f : A ⟶ X) (g : B ⟶ Y) (hf : Subcomplex.range f ≤ S) (hg : Subcomplex.range g ≤ T) :
    (Subcomplex.lift f hf ⊗ₘ Subcomplex.lift g hg) ≫ (S.ι ⊗ₘ T.ι) = f ⊗ₘ g := by
  rw [tensorHom_comp_tensorHom, Subcomplex.lift_ι, Subcomplex.lift_ι]

/-- The lift of a simplex of `nerveSubcategory P R` to the simplicial subcategory. -/
@[expose] def liftSimplex {n : ℕ} (σ : thickenedSimplex.{u} n ⟶ C)
    (hσ : σ ∈ (nerveSubcategory P R).obj (op ⦋n⦌)) :
    thickenedSimplex.{u} n ⟶ h.simplicialSubcategory where
  obj a := ⟨σ.obj a, nerveSubcategory_obj hσ a.as⟩
  map a b := Subcomplex.lift (σ.map a b) (by
    rw [range_le_vertexSpannedSubcomplex_iff]
    intro t
    rw [← (nerveEquiv (C := SimplicialThickening.Path a.as b.as)).symm_apply_apply t]
    exact nerveSubcategory_vertex h hσ a.as b.as
      (nerveEquiv (C := SimplicialThickening.Path a.as b.as) t))
  map_id a := by
    apply (cancel_mono (h.simplicialSubcategoryInclusion.map _ _)).1
    exact (Category.assoc _ _ _).trans
      ((σ.map_id a).trans (h.simplicialSubcategoryInclusion.map_id
        (⟨σ.obj a, nerveSubcategory_obj hσ a.as⟩ : {x : C // P x})).symm)
  map_comp a b c := by
    apply (cancel_mono (h.simplicialSubcategoryInclusion.map _ _)).1
    refine (Category.assoc _ _ _).trans ((σ.map_comp a b c).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (h.simplicialSubcategoryInclusion.map_comp
      (⟨σ.obj a, nerveSubcategory_obj hσ a.as⟩ : {x : C // P x})
      (⟨σ.obj b, nerveSubcategory_obj hσ b.as⟩ : {x : C // P x})
      (⟨σ.obj c, nerveSubcategory_obj hσ c.as⟩ : {x : C // P x}))).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ eComp SSet.{u} (σ.obj a) (σ.obj b) (σ.obj c))
      (lift_tensorHom_ι (σ.map a b) (σ.map b c) _ _).symm

theorem liftSimplex_comp {n : ℕ} (σ : thickenedSimplex.{u} n ⟶ C)
    (hσ : σ ∈ (nerveSubcategory P R).obj (op ⦋n⦌)) :
    h.liftSimplex σ hσ ≫ h.simplicialSubcategoryInclusion = σ :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun a b ↦ by
    exact Category.comp_id _

/-- **The nerve of a simplicial subcategory.** The image of the simplicial nerve of
`simplicialSubcategory P R` in the nerve of `C` is the subcategory spanned by the vertices
satisfying `P` and the edges whose enriched vertex satisfies `R`. -/
theorem range_simplicialNerve_simplicialSubcategoryInclusion :
    Subcomplex.range (simplicialNerveFunctor.map h.simplicialSubcategoryInclusion) =
      nerveSubcategory P R := by
  ext ⟨n⟩ σ
  induction n using SimplexCategory.rec with | _ n => ?_
  constructor
  · rintro ⟨τ, rfl⟩
    refine ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
    · have hnat : (simplicialNerveFunctor.obj C).map i.op
          ((simplicialNerveFunctor.map h.simplicialSubcategoryInclusion).app _ τ) =
          (simplicialNerveFunctor.map h.simplicialSubcategoryInclusion).app _
            ((simplicialNerveFunctor.obj h.simplicialSubcategory).map i.op τ) :=
        (ConcreteCategory.congr_hom
          ((simplicialNerveFunctor.map h.simplicialSubcategoryInclusion).naturality i.op) τ).symm
      rw [hnat, coherentNerveVertexEquiv_naturality]
      exact Subtype.property (coherentNerveVertexEquiv h.simplicialSubcategory _ : {x : C // P x})
    · have hnat : (simplicialNerveFunctor.obj C).map θ.op
          ((simplicialNerveFunctor.map h.simplicialSubcategoryInclusion).app _ τ) =
          (simplicialNerveFunctor.map h.simplicialSubcategoryInclusion).app _
            ((simplicialNerveFunctor.obj h.simplicialSubcategory).map θ.op τ) :=
        (ConcreteCategory.congr_hom
          ((simplicialNerveFunctor.map h.simplicialSubcategoryInclusion).naturality θ.op) τ).symm
      rw [hnat]
      let e := SSet.yonedaEquiv.symm ((simplicialNerveFunctor.obj h.simplicialSubcategory).map θ.op τ)
      let g : CoherentNerveEdge
          (coherentNerveVertexEquiv _ (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ e)))
          (coherentNerveVertexEquiv _ (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ e))) :=
        ⟨e, rfl, rfl⟩
      have hg : (g.map h.simplicialSubcategoryInclusion).val =
          SSet.yonedaEquiv.symm ((simplicialNerveFunctor.map h.simplicialSubcategoryInclusion).app _
            ((simplicialNerveFunctor.obj h.simplicialSubcategory).map θ.op τ)) := by
        change e ≫ _ = _
        rw [SSet.yonedaEquiv_symm_comp]
      rw [← hg, nerveEdgeSatisfies_iff, coherentNerveEdgeEquiv_naturality]
      exact (mem_vertexSpannedSubcomplex_zero_iff _ _).1 (coherentNerveEdgeEquiv _ _ g).2
  · intro hσ
    exact ⟨h.liftSimplex σ hσ, h.liftSimplex_comp σ hσ⟩

/-- The simplicial nerve of `simplicialSubcategory P R` is isomorphic to the subcategory
`nerveSubcategory P R` of the nerve of `C`, compatibly with the inclusions. -/
@[expose] def simplicialSubcategoryNerveIso :
    simplicialNerveFunctor.obj h.simplicialSubcategory ≅ (nerveSubcategory P R : SSet.{u}) :=
  asIso (Subcomplex.toRange (simplicialNerveFunctor.map h.simplicialSubcategoryInclusion)) ≪≫
    Subcomplex.eqToIso h.range_simplicialNerve_simplicialSubcategoryInclusion

theorem simplicialSubcategoryNerveIso_hom_ι :
    h.simplicialSubcategoryNerveIso.hom ≫ (nerveSubcategory P R).ι =
      simplicialNerveFunctor.map h.simplicialSubcategoryInclusion := by
  simp [simplicialSubcategoryNerveIso]

end IsSimplicialSubcategoryData

end

end HigherToposTheory
