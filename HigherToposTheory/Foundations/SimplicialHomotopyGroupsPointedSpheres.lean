module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.SpacesCotensorPoints
public import HigherToposTheory.Foundations.SimplicialHomotopyFibration
public import HigherToposTheory.Foundations.SimplicialHomotopyInvariance
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.CubicalBoundaryLifting
import HigherToposTheory.Chapter4.WeaklyContractibleRightAnodyneJoins
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.KanQuillenCriterion
import LeanFormalizations.Quasicategories.PrefixPointJoinHornIntersection
import LeanFormalizations.Quasicategories.SubcomplexRangePushout

/-!
# Simplicial homotopy groups and pointed spheres

Let `X` be a Kan complex, `x` a vertex of `X` and `n : ℕ`. The simplicial homotopy group
`SimplicialHomotopyGroup X n x` consists of the classes of `n`-simplices with boundary at `x`. We
compare it with the maps `∂Δ[n + 1] ⟶ X` which send the last vertex to `x`.

- `fibration_evalAtVertex`: evaluation of maps into a Kan complex at a vertex is a Kan fibration.
- `SimplicialHomotopyGroup.pointedSpheres`: the space of maps `∂Δ[n + 1] ⟶ X` which send the last
  vertex to `x`, as the fibre of the evaluation.
- `SimplicialHomotopyGroup.equivPointedSpheres`: the bijection of `πₙ(X, x)` with the set of path
  components of this space.
- `SimplicialHomotopyGroup.equivPointedSpheres_mk`: it sends the class of a simplex `p` to the
  sphere whose last face is `p` and whose other faces are constant
  (`SimplicialHomotopyGroup.exists_pointedSphereMap`).
- `SimplicialHomotopyGroup.eq_equivPointedSpheres_one`: a pointed sphere which is freely homotopic
  to a constant map corresponds to the neutral element.

## Method

A combinatorial homotopy, that is, an `(n + 1)`-simplex, gives a homotopy relative to the boundary
along a map `Δ[n] ⊗ Δ[1] ⟶ Δ[n + 1]`. The converse is
`SimplicialHomotopyGroup.mk_eq_mk_of_homotopy`. So `πₙ(X, x)` is the set of components of the space
of simplices with constant boundary. The boundary `∂Δ[n + 1]` is the union of the last horn and the
last face. Hence this space is the fibre of the restriction from pointed spheres to pointed maps of
the horn. The restriction is a Kan fibration over a contractible Kan complex, because the last
vertex is anodyne in the horn.
-/

public section

universe u

open CategoryTheory Limits Simplicial SSet MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed Opposite
open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories (boundaryLastVertex HasSimplicialHomotopyInverse
  anodyneExtensions_iff_mono_and_isIso_toKanHomotopyCategory_map
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms KanHomotopyCategory toKanHomotopyCategory
  isIso_toKanHomotopyCategory_map_of_anodyneExtensions
  hasSimplicialHomotopyInverse_pullback_snd_of_fibration kanComplex_standardPoint)

namespace HigherToposTheory

noncomputable section

private theorem pre_const_comp_pointCotensor {K X : SSet.{u}} (k : K _⦋0⦌) :
    (pre (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K)).app X ≫
      (LeanFormalizations.Quasicategories.pointCotensorNatIso.app X).hom = evalAtVertex k X := by
  have he : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 ((ihom K).obj X)) ≫
      ((SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ▷ _) = lift (SSet.const k) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h₁ := comp_evalAtVertex (stdSimplex.obj₀Equiv.symm 0)
    ((pre (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K)).app X)
  rw [uncurry_pre, ← Category.assoc, he] at h₁
  exact (congrArg (_ ≫ ·)
    (LeanFormalizations.Quasicategories.pointCotensorNatIso_hom_app X)).trans h₁

/-- Evaluation of maps into a Kan complex at a vertex is a Kan fibration. -/
instance fibration_evalAtVertex {K X : SSet.{u}} [X.KanComplex] (k : K _⦋0⦌) :
    Fibration (evalAtVertex k X) := by
  have : Mono (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) :=
    stdSimplex.isTerminalObj₀.mono_from _
  rw [← pre_const_comp_pointCotensor]
  infer_instance

namespace SimplicialHomotopyGroup

variable {X : SSet.{u}} {n : ℕ} {x : X _⦋0⦌}

/-! ### The boundary as a union of a horn and a face -/

private theorem horn_last_eq_iSup (n : ℕ) : SSet.horn.{u} (n + 1) (Fin.last (n + 1)) =
    ⨆ j : Fin (n + 1), stdSimplex.face {j.castSucc}ᶜ := by
  apply le_antisymm
  · rw [SSet.horn_eq_iSup]
    apply iSup_le
    rintro ⟨j, hj⟩
    refine Fin.lastCases (motive := fun k ↦ k ≠ Fin.last (n + 1) →
      SSet.stdSimplex.face.{u} {k}ᶜ ≤ ⨆ i : Fin (n + 1), SSet.stdSimplex.face {i.castSucc}ᶜ)
      (fun h ↦ (h rfl).elim)
      (fun i _ ↦ le_iSup (fun k : Fin (n + 1) ↦ SSet.stdSimplex.face.{u} {k.castSucc}ᶜ) i) j hj
  · exact iSup_le fun j ↦ SSet.face_le_horn j.castSucc _ (Fin.castSucc_ne_last j)

private theorem horn_sup_face (n : ℕ) :
    Subcomplex.range (SSet.horn.{u} (n + 1) (Fin.last (n + 1))).ι ⊔
      Subcomplex.range (stdSimplex.δ (Fin.last (n + 1))) = SSet.boundary (n + 1) := by
  rw [show Subcomplex.range (SSet.horn.{u} (n + 1) (Fin.last (n + 1))).ι = _ from
    Subfunctor.range_ι _, horn_last_eq_iSup, stdSimplex.range_δ, SSet.boundary_eq_iSup]
  let face (j : Fin (n + 2)) := stdSimplex.face.{u} {j}ᶜ
  change (⨆ j : Fin (n + 1), face j.castSucc) ⊔ face (Fin.last (n + 1)) = ⨆ j, face j
  apply le_antisymm
  · exact sup_le (iSup_le fun j ↦ le_iSup face j.castSucc) (le_iSup face (Fin.last (n + 1)))
  · refine iSup_le fun j ↦ ?_
    refine Fin.lastCases (motive := fun k ↦ face k ≤ _) le_sup_right (fun k ↦ ?_) j
    exact le_sup_of_le_left (le_iSup (fun j : Fin (n + 1) ↦ face j.castSucc) k)

private theorem horn_preimage_face (n : ℕ) :
    (SSet.horn.{u} (n + 1) (Fin.last (n + 1))).preimage (stdSimplex.δ (Fin.last (n + 1))) =
      SSet.boundary n := by
  rw [horn_last_eq_iSup, Subcomplex.preimage_iSup, SSet.boundary_eq_iSup]
  refine iSup_congr fun j ↦ ?_
  simpa only [Fin.succAbove_last] using
    LeanFormalizations.Quasicategories.preimage_face_delta.{u} (Fin.last (n + 1)) j

/-- The boundary of the last face of `Δ[n + 1]` lies in the last horn. -/
private def boundaryToHorn (n : ℕ) :
    (∂Δ[n] : SSet.{u}) ⟶ (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) :=
  Subcomplex.lift ((∂Δ[n]).ι ≫ stdSimplex.δ (Fin.last (n + 1))) (by
    rintro m _ ⟨z, rfl⟩
    exact (horn_preimage_face n).ge _ z.2)

private def hornToBoundary (n : ℕ) :
    (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
  (SSet.boundary (n + 1)).lift (SSet.horn (n + 1) (Fin.last (n + 1))).ι
    (horn_sup_face n ▸ le_sup_left)

private def faceToBoundary (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) :=
  (SSet.boundary (n + 1)).lift (stdSimplex.δ (Fin.last (n + 1)))
    (horn_sup_face n ▸ le_sup_right)

private theorem boundary_isPushout (n : ℕ) :
    IsPushout (boundaryToHorn.{u} n) (∂Δ[n]).ι (hornToBoundary n) (faceToBoundary n) := by
  have w : CommSq (boundaryToHorn.{u} n) (∂Δ[n]).ι (SSet.horn (n + 1) (Fin.last (n + 1))).ι
      (stdSimplex.δ (Fin.last (n + 1))) := ⟨Subcomplex.lift_ι _ _⟩
  have : Mono (boundaryToHorn.{u} n ≫ (SSet.horn (n + 1) (Fin.last (n + 1))).ι) := by
    rw [w.w]
    infer_instance
  refine Subcomplex.isPushout_of_range_sup_inf w (horn_sup_face n) ?_
  rw [w.w, show Subcomplex.range (SSet.horn.{u} (n + 1) (Fin.last (n + 1))).ι = _ from
    Subfunctor.range_ι _, ←
    LeanFormalizations.Quasicategories.image_preimage_eq_inf_range, horn_preimage_face,
    Subcomplex.image_eq_range]

private theorem isPullback_pre {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {a : B ⟶ D}
    {b : C ⟶ D} (h : IsPushout f g a b) (X : SSet.{u}) :
    IsPullback ((pre a).app X) ((pre b).app X) ((pre f).app X) ((pre g).app X) := by
  have hpo (T : SSet.{u}) : IsPushout (f ▷ T) (g ▷ T) (a ▷ T) (b ▷ T) := h.map (tensorRight T)
  have hcomm : (pre a).app X ≫ (pre f).app X = (pre b).app X ≫ (pre g).app X := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, h.w]
  refine ⟨⟨hcomm⟩, ⟨PullbackCone.isLimitAux' (PullbackCone.mk _ _ hcomm) (fun s ↦ ?_)⟩⟩
  have he : f ▷ s.pt ≫ uncurry s.fst = g ▷ s.pt ≫ uncurry s.snd := by
    rw [← uncurry_pre_app, ← uncurry_pre_app, s.condition]
  refine ⟨curry ((hpo s.pt).desc _ _ he), ?_, ?_, fun {m} h₁ h₂ ↦ ?_⟩
  · apply uncurry_injective
    rw [PullbackCone.mk_fst, uncurry_pre_app, uncurry_curry, IsPushout.inl_desc]
  · apply uncurry_injective
    rw [PullbackCone.mk_snd, uncurry_pre_app, uncurry_curry, IsPushout.inr_desc]
  · apply uncurry_injective
    rw [uncurry_curry]
    apply (hpo s.pt).hom_ext
    · rw [IsPushout.inl_desc, ← uncurry_pre_app]
      exact congrArg uncurry h₁
    · rw [IsPushout.inr_desc, ← uncurry_pre_app]
      exact congrArg uncurry h₂

/-! ### Relative homotopies -/

/-- The map `Δ[n] × Δ[1] ⟶ Δ[n + 1]` which is the inclusion of the last face at the time `0` and
moves the last vertex to the new vertex at the time `1`. -/
private def prismCollapse (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] where
  app m := ↾fun z ↦ stdSimplex.objMk (n := ⦋n + 1⦌) (m := m)
    { toFun i := if (stdSimplex.objEquiv z.1).toOrderHom i = Fin.last n ∧
        (stdSimplex.objEquiv z.2).toOrderHom i = 1 then Fin.last (n + 1)
        else ((stdSimplex.objEquiv z.1).toOrderHom i).castSucc
      monotone' i j hij := by
        have h₁ := (stdSimplex.objEquiv z.1).toOrderHom.monotone hij
        have h₂ := (stdSimplex.objEquiv z.2).toOrderHom.monotone hij
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · refine (hj ⟨?_, ?_⟩).elim
          · exact le_antisymm (Fin.le_last _) (hi.1 ▸ h₁)
          · exact le_antisymm (Fin.le_last _) (hi.2 ▸ h₂)
        · exact Fin.le_last _
        · exact Fin.castSucc_le_castSucc_iff.2 h₁ }
  naturality _ _ _ := rfl

private theorem prismCollapse_apply {n d : ℕ} (z : (Δ[n] : SSet.{u}) _⦋d⦌)
    (t : (Δ[1] : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    ((prismCollapse.{u} n).app (op ⦋d⦌) (z, t) : (Δ[n + 1] : SSet.{u}) _⦋d⦌) i =
      if z i = Fin.last n ∧ t i = 1 then Fin.last (n + 1) else (z i).castSucc := rfl

private theorem δ_app_apply {n d : ℕ} (j : Fin (n + 2)) (z : (Δ[n] : SSet.{u}) _⦋d⦌)
    (i : Fin (d + 1)) :
    ((stdSimplex.{u}.δ j).app (op ⦋d⦌) z : (Δ[n + 1] : SSet.{u}) _⦋d⦌) i = j.succAbove (z i) :=
  rfl

private theorem ι₀_prismCollapse (n : ℕ) :
    ι₀ ≫ prismCollapse.{u} n = stdSimplex.δ (Fin.last n).succ := by
  ext ⟨⟨d⟩⟩ z i
  refine congrArg Fin.val ?_
  refine (prismCollapse_apply z _ i).trans (Eq.trans ?_ (δ_app_apply _ z i).symm)
  rw [ite_eq_right (fun h ↦ zero_ne_one h.2), Fin.succ_last, Fin.succAbove_last]

private theorem ι₁_prismCollapse (n : ℕ) :
    ι₁ ≫ prismCollapse.{u} n = stdSimplex.δ (Fin.last n).castSucc := by
  ext ⟨⟨d⟩⟩ z i
  refine congrArg Fin.val ?_
  refine (prismCollapse_apply z _ i).trans (Eq.trans ?_ (δ_app_apply _ z i).symm)
  by_cases h : z i = Fin.last n
  · rw [ite_eq_left ⟨h, rfl⟩, h, Fin.succAbove_castSucc_self, Fin.succ_last]
  · rw [ite_eq_right (fun h' ↦ h h'.1), Fin.succAbove_of_castSucc_lt _ _
      (Fin.castSucc_lt_castSucc_iff.2 (Fin.lt_last_iff_ne_last.2 h))]

/-- A simplex of `Δ[n + 1]` which misses the vertex `j` lies in the face `j`. -/
private theorem exists_δ_app_eq {n d : ℕ} (j : Fin (n + 2)) (w : (Δ[n + 1] : SSet.{u}) _⦋d⦌)
    (hw : j ∉ Set.range w) : ∃ z, (stdSimplex.{u}.δ j).app (op ⦋d⦌) z = w := by
  have h : w ∈ (Subcomplex.range (stdSimplex.{u}.δ j)).obj (op ⦋d⦌) := by
    rw [stdSimplex.range_δ, stdSimplex.mem_face_iff]
    intro i
    simpa using fun h ↦ hw ⟨i, h⟩
  exact h

/-- A combinatorial homotopy gives a homotopy relative to the boundary. -/
private theorem nonempty_homotopy_of_relStruct {p q : X.PtSimplex n x}
    (h : p.RelStruct q (Fin.last n)) : Nonempty (RelativeMorphism.Homotopy q p) := by
  refine ⟨⟨prismCollapse n ≫ h.map, ?_, ?_, ?_⟩⟩
  · rw [← Category.assoc, ι₀_prismCollapse, h.δ_succ_map]
  · rw [← Category.assoc, ι₁_prismCollapse, h.δ_castSucc_map]
  · ext ⟨⟨d⟩⟩ ⟨z, t⟩
    change h.map.app _ ((prismCollapse n).app _ (z.1, t)) = (SSet.const x : Δ[n] ⟶ X).app _ z.1
    obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range z.1).1 z.2
    by_cases hj' : j = Fin.last n
    · subst hj'
      have hz : (prismCollapse n).app _ (z.1, t) =
          (stdSimplex.{u}.δ (Fin.last n).succ).app (op ⦋d⦌) z.1 := by
        refine stdSimplex.ext _ _ fun i ↦ ?_
        refine (prismCollapse_apply z.1 _ i).trans (Eq.trans ?_ (δ_app_apply _ z.1 i).symm)
        rw [ite_eq_right (fun h ↦ hj ⟨i, h.1⟩), Fin.succ_last, Fin.succAbove_last]
      rw [hz]
      refine (congrArg (fun f : Δ[n] ⟶ X ↦ f.app (op ⦋d⦌) z.1) h.δ_succ_map).trans ?_
      exact congrArg (fun f : (∂Δ[n] : SSet.{u}) ⟶ X ↦ f.app (op ⦋d⦌) z) q.comm
    · obtain ⟨w, hw⟩ := exists_δ_app_eq j.castSucc ((prismCollapse n).app _ (z.1, t)) (by
        rintro ⟨i, hi⟩
        rw [prismCollapse_apply] at hi
        split_ifs at hi with hi'
        · exact (Fin.castSucc_ne_last j) hi.symm
        · exact hj ⟨i, Fin.castSucc_injective _ hi⟩)
      rw [← hw]
      exact congrArg (fun f : Δ[n] ⟶ X ↦ f.app (op ⦋d⦌) w) (h.δ_map_of_lt _
        (Fin.castSucc_lt_castSucc_iff.2 (Fin.lt_last_iff_ne_last.2 hj')))

/-! ### Function complexes -/

private theorem symm_curry_app {A T : SSet.{u}} (φ : A ⊗ T ⟶ X)
    (t : T _⦋0⦌) : (functionSpaceVertexEquiv A X).symm ((curry φ).app (op ⦋0⦌) t) =
      lift (𝟙 A) (SSet.const t) ≫ φ := by
  apply (functionSpaceVertexEquiv A X).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp]
  let e := isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  change _ = SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (e.inv ≫ curry' (lift (𝟙 A) (SSet.const t) ≫ φ) ≫ 𝟙 _))
  rw [Equiv.symm_apply_apply, Category.comp_id]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, curry', uncurry_curry]
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [rightUnitor_hom]
  · simp [SSet.yonedaEquiv_symm_zero, SSet.comp_const]

private theorem uncurry_const (K T : SSet.{u}) (f : K ⟶ X) :
    uncurry (SSet.const (functionSpaceVertexEquiv K X f) : T ⟶ (ihom K).obj X) = fst K T ≫ f := by
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    SSet.stdSimplex.isTerminalObj₀.{u}
  have h : (SSet.const (SSet.functionSpaceVertexEquiv K X f) : (Δ[0] : SSet.{u}) ⟶ _) =
      e.inv ≫ curry' f := by
    rw [← SSet.yonedaEquiv_symm_zero]
    simp [SSet.functionSpaceVertexEquiv, e]
  let t := SSet.stdSimplex.isTerminalObj₀.from T
  have ht : (SSet.const (SSet.functionSpaceVertexEquiv K X f) : T ⟶ _) =
      t ≫ SSet.const (SSet.functionSpaceVertexEquiv K X f) := (SSet.comp_const _ _).symm
  rw [ht, h, uncurry_natural_left, uncurry_natural_left, curry', uncurry_curry,
    ← Category.assoc, ← Category.assoc]
  congr 1

private theorem const_ofSimplex_ι (K : SSet.{u}) (x : X _⦋0⦌) :
    (SSet.const ⟨x, Subcomplex.mem_ofSimplex_obj x⟩ : K ⟶ Subcomplex.ofSimplex x) ≫
      (Subcomplex.ofSimplex x).ι = SSet.const x := by
  simp

private theorem app_vertex_of_mem_fiber {E B : SSet.{u}} {p : E ⟶ B} {b : B _⦋0⦌}
    (v : (fiber p b : SSet.{u}) _⦋0⦌) : p.app (op ⦋0⦌) v.1 = b :=
  (congrArg (fun f : (fiber p b : SSet.{u}) ⟶ B ↦ f.app (op ⦋0⦌) v) fiber_ι_comp).trans (by simp)

variable (X n) in
/-- The restriction of maps to the boundary of a simplex. -/
private abbrev boundaryRestriction :
    (ihom (Δ[n] : SSet.{u})).obj X ⟶ (ihom (∂Δ[n] : SSet.{u})).obj X :=
  (pre (∂Δ[n]).ι).app X

variable (X n x) in
/-- The space of simplices whose boundary is constant. -/
private abbrev relativeSimplices : ((ihom (Δ[n] : SSet.{u})).obj X).Subcomplex :=
  fiber (boundaryRestriction X n) (functionSpaceVertexEquiv _ X (SSet.const x))

private def ptOfVertex (v : (relativeSimplices X n x : SSet.{u}) _⦋0⦌) : X.PtSimplex n x where
  map := (functionSpaceVertexEquiv _ X).symm v.1
  comm := by
    apply (functionSpaceVertexEquiv _ X).injective
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    exact (app_vertex_of_mem_fiber v).trans (congrArg _ (const_ofSimplex_ι _ x).symm)

private def vertexOfPt (p : X.PtSimplex n x) : (relativeSimplices X n x : SSet.{u}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv _ X p.map, mem_fiber (by
    rw [functionSpaceVertexEquiv_pre, p.comm]
    exact congrArg _ (const_ofSimplex_ι _ x))⟩

private theorem ptOfVertex_vertexOfPt (p : X.PtSimplex n x) : ptOfVertex (vertexOfPt p) = p := by
  ext : 1
  exact Equiv.symm_apply_apply _ _

private theorem vertexOfPt_ptOfVertex (v : (relativeSimplices X n x : SSet.{u}) _⦋0⦌) :
    vertexOfPt (ptOfVertex v) = v :=
  Subtype.ext (Equiv.apply_symm_apply _ _)

/-- Edges of the space of simplices with constant boundary are homotopies relative to the
boundary. -/
private theorem mk_eq_of_map [X.KanComplex] (φ : Δ[1] ⟶ (relativeSimplices X n x : SSet.{u}))
    {t₀ t₁ : (relativeSimplices X n x : SSet.{u}) _⦋0⦌}
    (h₀ : φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = t₀)
    (h₁ : φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = t₁) :
    mk (ptOfVertex t₀) = mk (ptOfVertex t₁) := by
  subst h₀ h₁
  have h (i : Fin 2) : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      uncurry (φ ≫ (relativeSimplices X n x).ι) =
        (ptOfVertex (φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))).map := by
    rw [← symm_curry_app, curry_uncurry]
    rfl
  refine mk_eq_mk_of_homotopy ⟨uncurry (φ ≫ (relativeSimplices X n x).ι), h 0, h 1, ?_⟩
  rw [← uncurry_pre_app, Category.assoc, fiber_ι_comp, SSet.comp_const, uncurry_const]
  exact congrArg _ (const_ofSimplex_ι _ x).symm

private theorem mk_eq_of_edge [X.KanComplex] {a b : (relativeSimplices X n x : SSet.{u}) _⦋0⦌}
    (e : Edge a b) : mk (ptOfVertex a) = mk (ptOfVertex b) := by
  refine mk_eq_of_map (SSet.yonedaEquiv.symm e.edge) ?_ ?_
  · have h := e.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
  · have h := e.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'

private theorem mk_vertexOfPt_eq {p q : X.PtSimplex n x} (H : RelativeMorphism.Homotopy p q) :
    π₀.mk (vertexOfPt p) = π₀.mk (vertexOfPt q) := by
  have h : curry H.h ≫ boundaryRestriction X n = SSet.const
      (functionSpaceVertexEquiv _ X (SSet.const x)) := by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry, H.rel, uncurry_const, const_ofSimplex_ι]
  let φ : (Δ[1] : SSet.{u}) ⟶ (relativeSimplices X n x : SSet.{u}) :=
    Subcomplex.lift (curry H.h) (range_le_fiber _ h)
  have hφ (i : Fin 2) (r : X.PtSimplex n x)
      (hr : lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H.h = r.map) :
      φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = vertexOfPt r := by
    apply Subtype.ext
    apply (functionSpaceVertexEquiv _ X).symm.injective
    exact (symm_curry_app _ _).trans (hr.trans (Equiv.symm_apply_apply _ _).symm)
  rw [← hφ 0 p H.h₀, ← hφ 1 q H.h₁]
  refine π₀.sound (Edge.mk (SSet.yonedaEquiv φ) ?_ ?_)
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]
  · rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
      SSet.yonedaEquiv_const]

variable (X n x) in
/-- The simplicial homotopy group as the components of the space of simplices with constant
boundary. -/
private def equivRelativeSimplices [X.KanComplex] :
    SimplicialHomotopyGroup X n x ≃ π₀ (relativeSimplices X n x : SSet.{u}) where
  toFun := Quot.lift (fun p ↦ π₀.mk (vertexOfPt p)) fun p q ⟨h⟩ ↦
    (mk_vertexOfPt_eq (nonempty_homotopy_of_relStruct h).some).symm
  invFun := π₀.lift (fun v ↦ mk (ptOfVertex v)) fun _ _ e ↦ mk_eq_of_edge e
  left_inv g := by
    induction g using induction_on with | h p =>
    exact congrArg mk (ptOfVertex_vertexOfPt p)
  right_inv c := by
    obtain ⟨v, rfl⟩ := c.mk_surjective
    exact congrArg π₀.mk (vertexOfPt_ptOfVertex v)

/-! ### Pointed spheres -/

private theorem pre_evalAtVertex {A A' T : SSet.{u}} (i : A ⟶ A') (k : A _⦋0⦌) :
    (pre i).app T ≫ evalAtVertex k T = evalAtVertex (i.app _ k) T := by
  have he : lift (SSet.const k) (𝟙 ((ihom A').obj T)) ≫ (i ▷ _) =
      lift (SSet.const (i.app _ k)) (𝟙 ((ihom A').obj T)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
  rw [comp_evalAtVertex, uncurry_pre, ← Category.assoc, he]
  simpa only [Category.id_comp, uncurry_id_eq_ev] using
    (comp_evalAtVertex (i.app _ k) (𝟙 ((ihom A').obj T))).symm

private theorem bijective_mapπ₀ {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : HasSimplicialHomotopyInverse f) : Function.Bijective (mapπ₀ f) :=
  (isIso_iff_bijective (π₀Functor.map f)).mp
    (simplicialGeometricWeakEquivalences_invertedBy_components f
      (simplicialGeometricWeakEquivalences_of_homotopyInverse hf))

/-- The last vertex of the last horn. -/
private def hornVertex (n : ℕ) : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), by
    rw [SSet.mem_horn_iff_notMem_range]
    refine ⟨0, (Fin.last_pos).ne, ?_⟩
    rintro ⟨i, hi⟩
    exact (Fin.last_pos (n := n)).ne' hi⟩

private theorem hornToBoundary_hornVertex (n : ℕ) :
    (hornToBoundary.{u} n).app (op ⦋0⦌) (hornVertex n) = boundaryLastVertex n := rfl

private theorem rlp_evalAtVertex_hornVertex (X : SSet.{u}) [X.KanComplex] (n : ℕ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (evalAtVertex (hornVertex.{u} n) X) := by
  have hv : anodyneExtensions (SSet.const (hornVertex.{u} n) : (Δ[0] : SSet.{u}) ⟶ _) := by
    rw [anodyneExtensions_iff_mono_and_isIso_toKanHomotopyCategory_map]
    refine ⟨stdSimplex.isTerminalObj₀.mono_from _, ?_⟩
    have h₁ : IsIso (toKanHomotopyCategory.map (SSet.horn.{u} (n + 1) (Fin.last (n + 1))).ι) :=
      isIso_toKanHomotopyCategory_map_of_anodyneExtensions (anodyneExtensions.horn_ι _)
    have h₂ : IsIso (toKanHomotopyCategory.map (SSet.const (hornVertex.{u} n) ≫
        (SSet.horn.{u} (n + 1) (Fin.last (n + 1))).ι : (Δ[0] : SSet.{u}) ⟶ _)) :=
      isIso_toKanHomotopyCategory_map_of_anodyneExtensions
        (anodyneExtensions_vertex_of_isWeaklyContractible _ (isWeaklyContractible_stdSimplex _))
    rw [CategoryTheory.Functor.map_comp] at h₂
    exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map
      (SSet.horn.{u} (n + 1) (Fin.last (n + 1))).ι)
  rw [← pre_const_comp_pointCotensor]
  exact (MorphismProperty.cancel_right_of_respectsIso
    (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) _ _).2
      (anodyneExtensions.rlp_pre hv)

variable (X n x) in
/-- Maps of the last horn into `X` which send the last vertex to `x`. -/
private abbrev pointedHorns : ((ihom (Λ[n + 1, Fin.last (n + 1)] : SSet.{u})).obj X).Subcomplex :=
  fiber (evalAtVertex (hornVertex n) X) x

variable (X n x) in
/-- Maps of the sphere `∂Δ[n + 1]` into `X` which send the last vertex to `x`. -/
abbrev pointedSpheres : ((ihom (∂Δ[n + 1] : SSet.{u})).obj X).Subcomplex :=
  fiber (evalAtVertex (boundaryLastVertex n) X) x

private theorem hornRestriction_evalAtVertex :
    (pre (hornToBoundary.{u} n)).app X ≫ evalAtVertex (hornVertex n) X =
      evalAtVertex (boundaryLastVertex n) X := by
  rw [pre_evalAtVertex, hornToBoundary_hornVertex]

variable (X n x) in
/-- Restriction of pointed spheres to the last horn. -/
private def pointedRestriction :
    (pointedSpheres X n x : SSet.{u}) ⟶ (pointedHorns X n x : SSet.{u}) :=
  Subcomplex.lift ((pointedSpheres X n x).ι ≫ (pre (hornToBoundary.{u} n)).app X)
    (range_le_fiber _ (by rw [Category.assoc, hornRestriction_evalAtVertex, fiber_ι_comp]))

private theorem isPullback_pointedRestriction :
    IsPullback (pointedSpheres X n x).ι (pointedRestriction X n x)
      ((pre (hornToBoundary.{u} n)).app X) (pointedHorns X n x).ι := by
  refine ⟨⟨(Subcomplex.lift_ι _ _).symm⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ Subcomplex.lift s.fst
    (range_le_fiber _ ?_)) (fun s ↦ Subcomplex.lift_ι _ _) (fun s ↦ ?_) fun s m hm _ ↦ ?_⟩⟩
  · rw [← hornRestriction_evalAtVertex, ← Category.assoc, s.condition, Category.assoc,
      fiber_ι_comp, SSet.comp_const]
  · rw [← cancel_mono (pointedHorns X n x).ι, Category.assoc, pointedRestriction,
      Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, s.condition]
  · rw [← cancel_mono (pointedSpheres X n x).ι]
    exact hm.trans (Subcomplex.lift_ι _ _).symm

private instance fibration_pointedRestriction [X.KanComplex] :
    Fibration (pointedRestriction X n x) := by
  have : Mono (hornToBoundary.{u} n) :=
    mono_of_mono_fac (Subcomplex.lift_ι _ _ : hornToBoundary.{u} n ≫ (∂Δ[n + 1]).ι = _)
  have h : Fibration ((pre (hornToBoundary.{u} n)).app X) := inferInstance
  exact (SSet.modelCategoryQuillen.fibration_iff _).2
    (SSet.modelCategoryQuillen.J.rlp.of_isPullback isPullback_pointedRestriction
      ((SSet.modelCategoryQuillen.fibration_iff _).1 h))

variable (X n x) in
private def constHorn : (pointedHorns X n x : SSet.{u}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv _ X (SSet.const x), mem_fiber (by
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    simp)⟩

variable (X n x) in
/-- Extension of a simplex with constant boundary by the constant map of the horn. -/
private def sphereOfSimplex :
    (relativeSimplices X n x : SSet.{u}) ⟶ (pointedSpheres X n x : SSet.{u}) :=
  Subcomplex.lift ((isPullback_pre (boundary_isPushout n) X).lift
    (SSet.const (functionSpaceVertexEquiv _ X (SSet.const x))) (relativeSimplices X n x).ι (by
      rw [fiber_ι_comp, SSet.const_comp, functionSpaceVertexEquiv_pre, SSet.comp_const]))
    (range_le_fiber _ (by
      rw [← hornRestriction_evalAtVertex, IsPullback.lift_fst_assoc, SSet.const_comp,
        evalAtVertex_app_functionSpaceVertexEquiv]
      simp))

private theorem sphereOfSimplex_horn :
    sphereOfSimplex X n x ≫ (pointedSpheres X n x).ι ≫ (pre (hornToBoundary.{u} n)).app X =
      SSet.const (functionSpaceVertexEquiv _ X (SSet.const x)) := by
  rw [sphereOfSimplex, Subcomplex.lift_ι_assoc, IsPullback.lift_fst]

private theorem sphereOfSimplex_face :
    sphereOfSimplex X n x ≫ (pointedSpheres X n x).ι ≫ (pre (faceToBoundary.{u} n)).app X =
      (relativeSimplices X n x).ι := by
  rw [sphereOfSimplex, Subcomplex.lift_ι_assoc, IsPullback.lift_snd]

private theorem isPullback_sphereOfSimplex :
    IsPullback (stdSimplex.isTerminalObj₀.from _) (sphereOfSimplex X n x)
      (SSet.const (constHorn X n x)) (pointedRestriction X n x) := by
  have hr : pointedRestriction X n x ≫ (pointedHorns X n x).ι =
      (pointedSpheres X n x).ι ≫ (pre (hornToBoundary.{u} n)).app X := Subcomplex.lift_ι _ _
  have hs (s : PullbackCone (SSet.const (constHorn X n x) : (Δ[0] : SSet.{u}) ⟶ _)
      (pointedRestriction X n x)) :
      s.snd ≫ (pointedSpheres X n x).ι ≫ (pre (hornToBoundary.{u} n)).app X =
        SSet.const (functionSpaceVertexEquiv _ X (SSet.const x)) := by
    rw [← hr, ← Category.assoc, ← s.condition, SSet.comp_const, SSet.const_comp]
    rfl
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ Subcomplex.lift
    (s.snd ≫ (pointedSpheres X n x).ι ≫ (pre (faceToBoundary.{u} n)).app X)
      (range_le_fiber _ ?_)) (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _) (fun s ↦ ?_)
        fun s m _ hm ↦ ?_⟩⟩
  · rw [← cancel_mono (pointedHorns X n x).ι, Category.assoc, Category.assoc, hr,
      sphereOfSimplex_horn, SSet.const_comp, SSet.comp_const]
    rfl
  · rw [Category.assoc, Category.assoc, ← (isPullback_pre (boundary_isPushout n) X).w,
      ← Category.assoc, ← Category.assoc, Category.assoc s.snd, hs, SSet.const_comp,
      functionSpaceVertexEquiv_pre, SSet.comp_const]
  · rw [← cancel_mono (pointedSpheres X n x).ι]
    apply (isPullback_pre (boundary_isPushout n) X).hom_ext
    · rw [Category.assoc, Category.assoc, sphereOfSimplex_horn, SSet.comp_const, Category.assoc, hs]
    · rw [Category.assoc, Category.assoc, sphereOfSimplex_face, Subcomplex.lift_ι, Category.assoc]
  · rw [← cancel_mono (relativeSimplices X n x).ι, Subcomplex.lift_ι, ← hm, Category.assoc,
      sphereOfSimplex_face]

private theorem isPullback_fiber {E B : SSet.{u}} (p : E ⟶ B) (b : B _⦋0⦌) :
    IsPullback (fiber p b).ι (stdSimplex.isTerminalObj₀.from _) p (SSet.const b) := by
  refine ⟨⟨by rw [fiber_ι_comp, SSet.comp_const]⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦
    Subcomplex.lift s.fst (range_le_fiber _ (s.condition.trans (SSet.comp_const _ _))))
      (fun s ↦ Subcomplex.lift_ι _ _) (fun s ↦ stdSimplex.isTerminalObj₀.hom_ext _ _)
        fun s m hm _ ↦ ?_⟩⟩
  rw [← cancel_mono (fiber p b).ι]
  exact hm.trans (Subcomplex.lift_ι _ _).symm

private theorem hasSimplicialHomotopyInverse_constHorn [X.KanComplex] :
    HasSimplicialHomotopyInverse (SSet.const (constHorn X n x) : (Δ[0] : SSet.{u}) ⟶ _) := by
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let r := stdSimplex.isTerminalObj₀.from (pointedHorns X n x : SSet.{u})
  have hr := hasSimplicialHomotopyInverse_of_rlp_monomorphisms r
    ((MorphismProperty.monomorphisms SSet.{u}).rlp.of_isPullback
      (isPullback_fiber _ x) (rlp_evalAtVertex_hornVertex X n))
  let P : KanHomotopyCategory.{u} := ⟨Δ[0], inferInstance⟩
  let C : KanHomotopyCategory.{u} := ⟨(pointedHorns X n x : SSet.{u}), inferInstance⟩
  let i : P.obj ⟶ C.obj := SSet.const (constHorn X n x)
  have h₁ : IsIso (KanHomotopyCategory.classOf (X := C) (Y := P) r) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hr
  have h₂ : KanHomotopyCategory.classOf (X := P) (Y := C) i ≫
      KanHomotopyCategory.classOf (X := C) (Y := P) r = 𝟙 _ := by
    rw [← KanHomotopyCategory.classOf_comp, ← KanHomotopyCategory.classOf_id]
    exact congrArg _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h₃ : IsIso (KanHomotopyCategory.classOf (X := P) (Y := C) i ≫
      KanHomotopyCategory.classOf (X := C) (Y := P) r) := by
    rw [h₂]
    infer_instance
  exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := P) (Y := C) i).1
    (IsIso.of_isIso_comp_right _ (KanHomotopyCategory.classOf (X := C) (Y := P) r))

private theorem bijective_mapπ₀_sphereOfSimplex [X.KanComplex] :
    Function.Bijective (mapπ₀ (sphereOfSimplex X n x)) := by
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have h := bijective_mapπ₀ (hasSimplicialHomotopyInverse_pullback_snd_of_fibration
    (SSet.const (constHorn X n x) : (Δ[0] : SSet.{u}) ⟶ _) (pointedRestriction X n x)
      hasSimplicialHomotopyInverse_constHorn)
  let e := (isPullback_sphereOfSimplex (X := X) (n := n) (x := x)).isoPullback
  have he : e.hom ≫ pullback.snd _ _ = sphereOfSimplex X n x := IsPullback.isoPullback_hom_snd _
  have h' : mapπ₀ (sphereOfSimplex X n x) = mapπ₀ (pullback.snd _ _) ∘ mapπ₀ e.hom := by
    funext c
    rw [← he, mapπ₀_comp_apply]
    rfl
  rw [h']
  exact h.comp ((isIso_iff_bijective (π₀Functor.map e.hom)).1 inferInstance)

/-- The map `∂Δ[n + 1] ⟶ X` given by a pointed sphere. -/
def pointedSphereMap (v : (pointedSpheres X n x : SSet.{u}) _⦋0⦌) : (∂Δ[n + 1] : SSet.{u}) ⟶ X :=
  (functionSpaceVertexEquiv _ X).symm v.1

variable (X n x) in
/-- **Homotopy groups by pointed spheres.** The simplicial homotopy group `πₙ(X, x)` of a Kan
complex is the set of path components of the space of maps `∂Δ[n + 1] ⟶ X` which send the last
vertex to `x`. -/
def equivPointedSpheres [X.KanComplex] :
    SimplicialHomotopyGroup X n x ≃ π₀ (pointedSpheres X n x : SSet.{u}) :=
  (equivRelativeSimplices X n x).trans (Equiv.ofBijective _ bijective_mapπ₀_sphereOfSimplex)

private theorem pre_app_pointedSphere {A : SSet.{u}} (i : A ⟶ (∂Δ[n + 1] : SSet.{u}))
    (v : (pointedSpheres X n x : SSet.{u}) _⦋0⦌) :
    i ≫ pointedSphereMap v = (functionSpaceVertexEquiv _ X).symm
      (((pointedSpheres X n x).ι ≫ (pre i).app X).app (op ⦋0⦌) v) := by
  apply (functionSpaceVertexEquiv _ X).injective
  rw [← functionSpaceVertexEquiv_pre, pointedSphereMap, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  rfl

private theorem pre_app_sphereOfSimplex {A : SSet.{u}} (i : A ⟶ (∂Δ[n + 1] : SSet.{u}))
    {f : (relativeSimplices X n x : SSet.{u}) ⟶ (ihom A).obj X}
    (hf : sphereOfSimplex X n x ≫ (pointedSpheres X n x).ι ≫ (pre i).app X = f)
    (w : (relativeSimplices X n x : SSet.{u}) _⦋0⦌) :
    i ≫ pointedSphereMap ((sphereOfSimplex X n x).app (op ⦋0⦌) w) =
      (functionSpaceVertexEquiv _ X).symm (f.app (op ⦋0⦌) w) := by
  rw [pre_app_pointedSphere, ← hf]
  rfl

private theorem face_sphereOfSimplex (p : X.PtSimplex n x) :
    boundary.ι (Fin.last (n + 1)) ≫
      pointedSphereMap ((sphereOfSimplex X n x).app (op ⦋0⦌) (vertexOfPt p)) = p.map := by
  have h : boundary.ι (Fin.last (n + 1)) = faceToBoundary.{u} n := by
    rw [← cancel_mono (∂Δ[n + 1]).ι, boundary.ι_ι]
    exact (Subcomplex.lift_ι _ _).symm
  rw [h, pre_app_sphereOfSimplex _ sphereOfSimplex_face]
  exact Equiv.symm_apply_apply _ _

private theorem face_castSucc_sphereOfSimplex (p : X.PtSimplex n x) (j : Fin (n + 1)) :
    boundary.ι j.castSucc ≫
      pointedSphereMap ((sphereOfSimplex X n x).app (op ⦋0⦌) (vertexOfPt p)) = SSet.const x := by
  have h : boundary.ι j.castSucc = horn.ι (Fin.last (n + 1)) j.castSucc (Fin.castSucc_ne_last j) ≫
      hornToBoundary.{u} n := by
    rw [← cancel_mono (∂Δ[n + 1]).ι, boundary.ι_ι, Category.assoc]
    exact ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans (horn.ι_ι _ _ _)).symm
  rw [h, Category.assoc, pre_app_sphereOfSimplex _ sphereOfSimplex_horn]
  simp

/-- A pointed simplex `p` gives a pointed sphere, whose last face is `p` and whose other faces are
constant. -/
theorem exists_pointedSphereMap (p : X.PtSimplex n x) :
    ∃ v : (pointedSpheres X n x : SSet.{u}) _⦋0⦌,
      boundary.ι (Fin.last (n + 1)) ≫ pointedSphereMap v = p.map ∧
        ∀ j : Fin (n + 1), boundary.ι j.castSucc ≫ pointedSphereMap v = SSet.const x :=
  ⟨_, face_sphereOfSimplex p, face_castSucc_sphereOfSimplex p⟩

/-- The class of a pointed simplex `p` corresponds to the pointed sphere with last face `p` and
constant other faces. -/
theorem equivPointedSpheres_mk [X.KanComplex] {p : X.PtSimplex n x}
    {v : (pointedSpheres X n x : SSet.{u}) _⦋0⦌}
    (h : boundary.ι (Fin.last (n + 1)) ≫ pointedSphereMap v = p.map)
    (h' : ∀ j : Fin (n + 1), boundary.ι j.castSucc ≫ pointedSphereMap v = SSet.const x) :
    equivPointedSpheres X n x (mk p) = π₀.mk v := by
  change π₀.mk ((sphereOfSimplex X n x).app (op ⦋0⦌) (vertexOfPt p)) = _
  refine congrArg π₀.mk (Subtype.ext ((functionSpaceVertexEquiv _ X).symm.injective ?_))
  refine boundary.hom_ext fun j ↦ ?_
  induction j using Fin.lastCases with
  | last => exact (face_sphereOfSimplex p).trans h.symm
  | cast j => exact (face_castSucc_sphereOfSimplex p j).trans (h' j).symm

/-- **Null-homotopic spheres.** A pointed sphere which is homotopic to a constant map, by a homotopy
that may move the base point, represents the neutral element. -/
theorem eq_equivPointedSpheres_one [X.KanComplex] {d : π₀ (pointedSpheres X n x : SSet.{u})}
    {y : X _⦋0⦌} (h : mapπ₀ (pointedSpheres X n x).ι d = simplicialMapClass (SSet.const y)) :
    d = equivPointedSpheres X n x 1 := by
  obtain ⟨g, rfl⟩ := (equivPointedSpheres X n x).surjective d
  induction g using induction_on with | h p =>
  obtain ⟨v, hv, hv'⟩ := exists_pointedSphereMap p
  rw [equivPointedSpheres_mk hv hv'] at h
  have h₁ : simplicialMapClass (pointedSphereMap v) = simplicialMapClass (SSet.const y) := by
    refine Eq.trans ?_ h
    exact congrArg π₀.mk (Equiv.apply_symm_apply _ _)
  obtain ⟨f, hf⟩ := (exists_simplex_extension_iff_simplicialMapClass_eq_const _).2 ⟨y, h₁⟩
  refine congrArg _ (mk_eq_mk_of_relStruct (p := .const) ⟨f, ?_, ?_, fun j hj ↦ ?_,
    fun j hj ↦ ?_⟩).symm
  · rw [← boundary.ι_ι, Category.assoc, hf, hv']
    simp
  · rw [Fin.succ_last, ← boundary.ι_ι, Category.assoc, hf, hv]
  · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (hj.trans (Fin.castSucc_lt_last _)).ne
    rw [← boundary.ι_ι, Category.assoc, hf, hv']
  · rw [Fin.succ_last] at hj
    exact ((Fin.le_last j).not_gt hj).elim

end SimplicialHomotopyGroup

end

end HigherToposTheory
