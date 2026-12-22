module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
public import HigherToposTheory.Chapter4.IdempotentCoherence
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.FilteredDiagramSimplices
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter6.CoequalizerSelfPullback
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.SimplicialSquareGluing

/-!
# Sequential diagrams and their steps

Tools for the proof of
[HTT Lemma 5.5.4.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=497), April 2017,
printed p. 479, which compares two diagrams along an alternating sequence.

A diagram on the spine of `ℕ` is determined up to homotopy by its successor edges in the homotopy
category (`areHomotopic_of_natSpine_homMk_eq`). Hence two diagrams have equivalent colimits when
they agree in this sense along cofinal sequences
(`nonempty_iso_colimitConeApex_of_cofinal_natSpine`). In the other direction, a sequence of edges
extends to a diagram on the nerve of `ℕ` (`exists_sequentialDiagram_of_edges`), and an alternating
sequence `x₀ ⟶ y₀ ⟶ x₁ ⟶ y₁ ⟶ ⋯` gives a diagram that contains the sequence of composites
`xₙ ⟶ xₙ₊₁` at the even places and that of the composites `yₙ ⟶ yₙ₊₁` at the odd places
(`exists_interleaving_diagram`).

A monotone map from a directed poset is cofinal on nerves when its values are cofinal in the usual
sense (`isCofinal_nerveMap_of_isDirected`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Diagrams on the spine of `N(ℤ≥0)` -/

/-- Two edges with the same end points and the same class in the homotopy category bound a square
whose vertical sides are degenerate. The first coordinate runs along the edges. -/
private theorem exists_square_of_homMk_eq {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    {d d' : C.Edge x y} (h : HomotopyCategory.homMk d = HomotopyCategory.homMk d') :
    ∃ Q : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      SSet.ι₀ ≫ Q = SSet.yonedaEquiv.symm d.edge ∧
      SSet.ι₁ ≫ Q = SSet.yonedaEquiv.symm d'.edge ∧
      leftCylinderEndpoint 0 Δ[1] ≫ Q = SSet.yonedaEquiv.symm (Edge.id x).edge ∧
      leftCylinderEndpoint 1 Δ[1] ≫ Q = SSet.yonedaEquiv.symm (Edge.id y).edge := by
  obtain ⟨s⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (e := d) (f := Edge.id y) (g := d) (by rw [HomotopyCategory.homMk_id, Category.comp_id])
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (e := Edge.id x) (f := d') (g := d) (by rw [HomotopyCategory.homMk_id, Category.id_comp, h])
  have hst : stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm s.simplex =
      stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm t.simplex := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ (s.d₁.trans t.d₁.symm)
  refine ⟨SimplicialSquareGluing.glue _ _ hst, ?_, ?_, ?_, ?_⟩
  · rw [SimplicialSquareGluing.horizontal0_glue, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ s.d₂
  · rw [SimplicialSquareGluing.horizontal1_glue, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ t.d₀
  · rw [SimplicialSquareGluing.vertical0_glue, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ t.d₂
  · rw [SimplicialSquareGluing.vertical1_glue, stdSimplex.δ_comp_yonedaEquiv_symm]
    exact congrArg _ s.d₀

/-- Every vertex of the spine is the source of one of its edges. -/
private theorem natSpine_vertex_eq (t : (natSpine.{u} : SSet.{u}) _⦋0⦌) :
    ∃ n, t = SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ natSpineSucc n) := by
  refine ⟨(t.val.obj 0).down, Subtype.ext (ComposableArrows.ext₀ ?_)⟩
  rw [stdSimplex.yonedaEquiv_δ_comp, natSpineSucc, Equiv.apply_symm_apply]
  rfl

/-- **Diagrams on the spine are determined by the homotopy classes of their edges.** Two diagrams
on the spine of `N(ℤ≥0)` with the same vertices are homotopic if corresponding edges agree in the
homotopy category. -/
theorem areHomotopic_of_natSpine_homMk_eq {C : SSet.{u}} [C.Quasicategory]
    {f g : (natSpine.{u} : SSet.{u}) ⟶ C} (x : ℕ → C _⦋0⦌)
    (d d' : ∀ n, C.Edge (x n) (x (n + 1)))
    (hf : ∀ n, natSpineSucc n ≫ f = SSet.yonedaEquiv.symm (d n).edge)
    (hg : ∀ n, natSpineSucc n ≫ g = SSet.yonedaEquiv.symm (d' n).edge)
    (h : ∀ n, HomotopyCategory.homMk (d n) = HomotopyCategory.homMk (d' n)) :
    AreHomotopic f g := by
  choose Q h₀ h₁ hl hr using fun n ↦ exists_square_of_homMk_eq (h n)
  let E (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    curry ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ Q n)
  -- The square `Q n` restricted to a vertical side.
  have side (i : Fin 2) (n : ℕ) {v : (Δ[0] : SSet.{u}) ⟶ Δ[1]}
      (hv : v = SSet.const (stdSimplex.obj₀Equiv.symm i)) : v ≫ E n =
        curry (fst _ _ ≫ leftCylinderEndpoint i Δ[1] ≫ Q n) := by
    subst hv
    dsimp only [E]
    rw [← curry_natural_left, ← Category.assoc, ← Category.assoc]
    congr 2
  have he (n : ℕ) : stdSimplex.δ (0 : Fin 2) ≫ E n = stdSimplex.δ (1 : Fin 2) ≫ E (n + 1) := by
    rw [side 1 n stdSimplex.δ_zero_eq_const, side 0 (n + 1) stdSimplex.δ_one_eq_const, hl, hr]
  obtain ⟨H, hH⟩ : ∃ H : (natSpine.{u} : SSet.{u}) ⊗ Δ[1] ⟶ C,
      ∀ n, natSpineSucc n ▷ Δ[1] ≫ H = Q n := by
    refine ⟨(β_ _ _).hom ≫ uncurry (natSpineDiagram E he), fun n ↦ ?_⟩
    have hE : natSpineSucc n ≫ natSpineDiagram E he = E n := natSpineSucc_diagram E he n
    rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
      ← uncurry_natural_left, hE]
    dsimp only [E]
    rw [uncurry_curry, ← Category.assoc]
    simp
  have e₀ : SSet.ι₀ ≫ H = f := natSpine_hom_ext fun n ↦ by
    rw [hf, ← h₀, ← hH, ← Category.assoc, ← Category.assoc, SSet.ι₀_comp]
  have e₁ : SSet.ι₁ ≫ H = g := natSpine_hom_ext fun n ↦ by
    rw [hg, ← h₁, ← hH, ← Category.assoc, ← Category.assoc, SSet.ι₁_comp]
  rw [← e₀, ← e₁, areHomotopic_iff_functionSpaceIsoClass_eq]
  refine functionSpaceIsoClass_eq_of_cylinder H fun t ↦ ?_
  obtain ⟨n, rfl⟩ := natSpine_vertex_eq t
  have hid : cylinderEdge H (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ natSpineSucc n)) =
      (Edge.id (x n)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← hl n, ← hH, cylinderEdge, Equiv.symm_apply_apply, ← Category.assoc]
    congr 1
  exact ⟨(Edge.InvStruct.invStructId (x n)).ofEq hid.symm⟩

/-! ### Cone points of sequential diagrams -/

/-- Homotopic maps agree on vertices up to isomorphism in the homotopy category. -/
private theorem nonempty_iso_vertex_of_areHomotopic {K X : SSet.{u}} {f g : K ⟶ X}
    (h : AreHomotopic f g) (k : K _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) k) ≅
      HomotopyCategory.mk (g.app (op ⦋0⦌) k)) := by
  obtain ⟨e⟩ := h
  have hv (f : K ⟶ X) : (evalAtVertex k X).app (op ⦋0⦌)
      ((functorSimplicialSetVertexEquiv K X).symm f) = f.app (op ⦋0⦌) k := by
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    exact evalAtVertex_app_functionSpaceVertexEquiv f k
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (hv f).symm) ≪≫
    (mapHomotopyCategory (evalAtVertex k X)).mapIso e ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hv g))⟩

/-- Colimit cones of homotopic diagrams have equivalent cone points. -/
private theorem nonempty_iso_colimitConeApex_of_areHomotopic {K X : SSet.{u}} [X.Quasicategory]
    {q r : simplicialRightCone K ⟶ X} (hq : IsColimitDiagram q) (hr : IsColimitDiagram r)
    (h : AreHomotopic (simplicialRightConeDiagram.app K ≫ q)
      (simplicialRightConeDiagram.app K ≫ r)) :
    Nonempty (HomotopyCategory.mk (colimitConeApex q) ≅
      HomotopyCategory.mk (colimitConeApex r)) := by
  have : Mono (simplicialRightConeDiagram.app K) :=
    LeanFormalizations.Quasicategories.mono_rightConeInclusion K
  obtain ⟨q', hq', hqq⟩ := exists_homotopic_extension (simplicialRightConeDiagram.app K) q h
  obtain ⟨e⟩ := isomorphic_colimitConeApex_of_same_base
    ((isColimitDiagram_iff_of_areHomotopic hqq).1 hq) hr hq'
  obtain ⟨e'⟩ := nonempty_iso_vertex_of_areHomotopic hqq (simplicialRightConeVertex K)
  have hv (p : simplicialRightCone K ⟶ X) :
      colimitConeApex p = p.app (op ⦋0⦌) (simplicialRightConeVertex K) := SSet.yonedaEquiv_comp _ _
  exact ⟨eqToIso (congrArg _ (hv q)) ≪≫ e' ≪≫ eqToIso (congrArg _ (hv q').symm) ≪≫ e⟩

/-- Let two diagrams have cofinal sequences in their shapes. If the resulting sequential diagrams
have the same vertices, and corresponding edges with the same classes in the homotopy category,
then the two diagrams have equivalent colimits. -/
theorem nonempty_iso_colimitConeApex_of_cofinal_natSpine {K L C : SSet.{u}} [C.Quasicategory]
    {i : (natSpine.{u} : SSet.{u}) ⟶ K} {j : (natSpine.{u} : SSet.{u}) ⟶ L}
    (hi : IsCofinal i) (hj : IsCofinal j)
    {c : simplicialRightCone K ⟶ C} {c' : simplicialRightCone L ⟶ C}
    (hc : IsColimitDiagram c) (hc' : IsColimitDiagram c')
    (x : ℕ → C _⦋0⦌) (d d' : ∀ n, C.Edge (x n) (x (n + 1)))
    (hd : ∀ n, natSpineSucc n ≫ i ≫ simplicialRightConeDiagram.app K ≫ c =
      SSet.yonedaEquiv.symm (d n).edge)
    (hd' : ∀ n, natSpineSucc n ≫ j ≫ simplicialRightConeDiagram.app L ≫ c' =
      SSet.yonedaEquiv.symm (d' n).edge)
    (h : ∀ n, HomotopyCategory.homMk (d n) = HomotopyCategory.homMk (d' n)) :
    Nonempty (HomotopyCategory.mk (colimitConeApex c) ≅
      HomotopyCategory.mk (colimitConeApex c')) := by
  have base {M : SSet.{u}} (k : (natSpine.{u} : SSet.{u}) ⟶ M) (t : simplicialRightCone M ⟶ C) :
      simplicialRightConeDiagram.app _ ≫ simplicialRightConeFunctor.map k ≫ t =
        k ≫ simplicialRightConeDiagram.app M ≫ t := by
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
    rfl
  have apex {M : SSet.{u}} (k : (natSpine.{u} : SSet.{u}) ⟶ M) (t : simplicialRightCone M ⟶ C) :
      colimitConeApex (simplicialRightConeFunctor.map k ≫ t) = colimitConeApex t := by
    have hk : simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map k =
        simplicialRightConePoint.app M :=
      (simplicialRightConePoint.naturality k).symm.trans (Category.id_comp _)
    exact congrArg SSet.yonedaEquiv
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ t) hk))
  obtain ⟨e⟩ := nonempty_iso_colimitConeApex_of_areHomotopic
    ((hi.isColimitDiagram_reindex_iff c).2 hc) ((hj.isColimitDiagram_reindex_iff c').2 hc')
    ((congrArg₂ AreHomotopic (base i c) (base j c')).mpr
      (areHomotopic_of_natSpine_homMk_eq x d d' hd hd' h))
  exact ⟨eqToIso (congrArg _ (apex i c).symm) ≪≫ e ≪≫ eqToIso (congrArg _ (apex j c'))⟩

/-! ### Cofinal sequences in posets -/

/-- A monotone map out of a directed poset has a cofinal nerve as soon as every element of the
target lies below one of its values. -/
theorem isCofinal_nerveMap_of_isDirected {A B : Type u} [PartialOrder A] [PartialOrder B]
    [IsDirectedOrder A] {f : A → B} (hf : Monotone f) (h : ∀ b, ∃ a, b ≤ f a) :
    IsCofinal (nerveMap hf.functor) := by
  refine (isCofinal_nerveMap_iff hf.functor).2 fun d ↦ ?_
  have hom {s t : StructuredArrow d hf.functor} (g : s.right ⟶ t.right) : s ⟶ t :=
    StructuredArrow.homMk g (Subsingleton.elim _ _)
  have : Nonempty (StructuredArrow d hf.functor) :=
    (h d).elim fun a ha ↦ ⟨StructuredArrow.mk (Y := a) (homOfLE ha)⟩
  have : CategoryTheory.IsFiltered (StructuredArrow d hf.functor) :=
    { cocone_objs s t := by
        obtain ⟨a, h₁, h₂⟩ := exists_ge_ge s.right t.right
        exact ⟨StructuredArrow.mk (Y := a) (s.hom ≫ hf.functor.map (homOfLE h₁)),
          hom (homOfLE h₁), hom (homOfLE h₂), trivial⟩
      cocone_maps _ t f g := ⟨t, 𝟙 t, by
        rw [StructuredArrow.hom_ext f g (Subsingleton.elim _ _)]⟩ }
  exact isWeaklyContractible_nerve_of_isFiltered

/-- The functor `ℤ≥0 ⥤ A` of a monotone sequence, with the lift of `ℤ≥0` as source. -/
@[expose] def natSequenceFunctor {A : Type u} [PartialOrder A] {a : ℕ → A} (ha : Monotone a) :
    ULift.{u} ℕ ⥤ A :=
  Monotone.functor (f := fun n ↦ a n.down) fun _ _ h ↦ ha h

/-- A monotone sequence restricts to the spine as the sequence of its successive edges. -/
theorem natSpineSucc_natSequenceFunctor {A : Type u} [PartialOrder A] {a : ℕ → A}
    (ha : Monotone a) (n : ℕ) :
    natSpineSucc n ≫ natSpine.{u}.ι ≫ nerveMap (natSequenceFunctor ha) =
      SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE (ha n.le_succ))).edge := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, natSpineSucc, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)

/-- A monotone sequence in a poset is cofinal along the spine if every element of the poset lies
below one of its terms. -/
theorem isCofinal_natSpine_natSequenceFunctor {A : Type u} [PartialOrder A] {a : ℕ → A}
    (ha : Monotone a) (h : ∀ b, ∃ n, b ≤ a n) :
    IsCofinal (natSpine.{u}.ι ≫ nerveMap (natSequenceFunctor ha)) :=
  isCofinal_natSpine_ι.comp (isCofinal_nerveMap_of_isDirected _ fun b ↦
    (h b).elim fun n hn ↦ ⟨ULift.up n, hn⟩)

/-! ### Interleaving two sequences -/

/-- A sequence of composable edges extends to a diagram on `N(ℤ≥0)`. -/
theorem exists_sequentialDiagram_of_edges {C : SSet.{u}} [C.Quasicategory] (z : ℕ → C _⦋0⦌)
    (e : ∀ m, C.Edge (z m) (z (m + 1))) :
    ∃ Φ : nerve (ULift.{u} ℕ) ⟶ C, ∀ m, Φ.app (op ⦋1⦌) (natSuccEdge m) = (e m).edge := by
  let E (m : ℕ) : (Δ[1] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm (e m).edge
  have hE (m : ℕ) : stdSimplex.δ (0 : Fin 2) ≫ E m = stdSimplex.δ (1 : Fin 2) ≫ E (m + 1) := by
    dsimp only [E]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm, (e m).tgt_eq,
      (e (m + 1)).src_eq]
  have hq : innerFibrations (terminal.from C) :=
    (innerFibration_iff _).1 ((quasicategory_iff_innerFibration C).1 inferInstance)
  have sq : CommSq (natSpineDiagram E hE) natSpine.{u}.ι (terminal.from C) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((innerAnodyneExtensions_natSpine_ι _ hq).sq_hasLift sq).exists_lift
  refine ⟨l.l, fun m ↦ ?_⟩
  have h : natSpineSucc m ≫ natSpine.{u}.ι ≫ l.l = E m := by
    rw [l.fac_left, natSpineSucc_diagram]
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, natSpineSucc, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
  exact h'

/-- Two successive edges of a diagram on `N(ℤ≥0)` compose to its edge of length two. -/
private theorem exists_edge_of_length_two {C : SSet.{u}} (Φ : nerve (ULift.{u} ℕ) ⟶ C) (m : ℕ)
    {x y z : C _⦋0⦌} (e : C.Edge x y) (e' : C.Edge y z)
    (he : Φ.app (op ⦋1⦌) (natSuccEdge m) = e.edge)
    (he' : Φ.app (op ⦋1⦌) (natSuccEdge (m + 1)) = e'.edge) :
    ∃ d : C.Edge x z,
      d.edge = Φ.app (op ⦋1⦌) (nerve.edgeMk (homOfLE (ULift.up_le.2 (by lia : m ≤ m + 2)) :
        (ULift.up m : ULift.{u} ℕ) ⟶ ULift.up (m + 2))).edge ∧
      HomotopyCategory.homMk e ≫ HomotopyCategory.homMk e' = HomotopyCategory.homMk d := by
  let f₁ : (ULift.up m : ULift.{u} ℕ) ⟶ ULift.up (m + 1) := homOfLE (ULift.up_le.2 (by lia))
  let f₂ : (ULift.up (m + 1) : ULift.{u} ℕ) ⟶ ULift.up (m + 2) := homOfLE (ULift.up_le.2 (by lia))
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff f₁ f₂ (f₁ ≫ f₂)).2 rfl
  let d₀ := (nerve.edgeMk (f₁ ≫ f₂)).map Φ
  have h₁ : ((nerve.edgeMk f₁).map Φ).edge = e.edge := he
  have h₂ : ((nerve.edgeMk f₂).map Φ).edge = e'.edge := he'
  have hx : Φ.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up m)) = x := by
    rw [← ((nerve.edgeMk f₁).map Φ).src_eq, h₁, e.src_eq]
  have hz : Φ.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up (m + 2))) = z := by
    rw [← ((nerve.edgeMk f₂).map Φ).tgt_eq, h₂, e'.tgt_eq]
  exact ⟨d₀.ofEq hx hz, rfl, HomotopyCategory.homMk_comp_homMk ((s.map Φ).ofEq h₁ h₂ rfl)⟩

/-- **Interleaving.** Let edges `f n : x n ⟶ y n` and `g n : y n ⟶ x (n + 1)` be given. There is a
diagram on `N(ℤ≥0)` whose restrictions to the even and to the odd numbers are, on successive
edges, the composites of `f n` with `g n` and of `g n` with `f (n + 1)`. -/
theorem exists_interleaving_diagram {C : SSet.{u}} [C.Quasicategory] {x y : ℕ → C _⦋0⦌}
    (f : ∀ n, C.Edge (x n) (y n)) (g : ∀ n, C.Edge (y n) (x (n + 1))) :
    ∃ (Φ : nerve (ULift.{u} ℕ) ⟶ C) (d : ∀ n, C.Edge (x n) (x (n + 1)))
      (d' : ∀ n, C.Edge (y n) (y (n + 1))),
      (∀ n, (d n).edge = Φ.app (op ⦋1⦌) (nerve.edgeMk (homOfLE (ULift.up_le.2
        (by lia : 2 * n ≤ 2 * (n + 1)))
          : (ULift.up (2 * n) : ULift.{u} ℕ) ⟶ ULift.up (2 * (n + 1)))).edge) ∧
      (∀ n, (d' n).edge = Φ.app (op ⦋1⦌) (nerve.edgeMk (homOfLE (ULift.up_le.2
        (by lia : 2 * n + 1 ≤ 2 * (n + 1) + 1))
          : (ULift.up (2 * n + 1) : ULift.{u} ℕ) ⟶ ULift.up (2 * (n + 1) + 1))).edge) ∧
      (∀ n, HomotopyCategory.homMk (f n) ≫ HomotopyCategory.homMk (g n) =
        HomotopyCategory.homMk (d n)) ∧
      ∀ n, HomotopyCategory.homMk (g n) ≫ HomotopyCategory.homMk (f (n + 1)) =
        HomotopyCategory.homMk (d' n) := by
  let z (m : ℕ) : C _⦋0⦌ := if m % 2 = 0 then x (m / 2) else y (m / 2)
  have z₀ (n : ℕ) : z (2 * n) = x n := by simp [z]
  have z₁ (n : ℕ) : z (2 * n + 1) = y n := by
    simp [z, Nat.add_mod, show (2 * n + 1) / 2 = n by lia]
  have key (m : ℕ) : ∃ e : C.Edge (z m) (z (m + 1)),
      (∀ n, m = 2 * n → e.edge = (f n).edge) ∧ ∀ n, m = 2 * n + 1 → e.edge = (g n).edge := by
    obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' m
    · refine ⟨(f n).ofEq (z₀ n).symm (z₁ n).symm, fun k hk ↦ ?_, fun k hk ↦ by lia⟩
      obtain rfl : n = k := by lia
      rfl
    · refine ⟨(g n).ofEq (z₁ n).symm (z₀ (n + 1)).symm, fun k hk ↦ by lia, fun k hk ↦ ?_⟩
      obtain rfl : n = k := by lia
      rfl
  choose e he₀ he₁ using key
  obtain ⟨Φ, hΦ⟩ := exists_sequentialDiagram_of_edges z e
  choose d hd hd' using fun n ↦ exists_edge_of_length_two Φ (2 * n) (f n) (g n)
    ((hΦ _).trans (he₀ _ n rfl)) ((hΦ _).trans (he₁ _ n rfl))
  choose d' hd₁ hd₁' using fun n ↦ exists_edge_of_length_two Φ (2 * n + 1) (g n) (f (n + 1))
    ((hΦ _).trans (he₁ _ n rfl)) ((hΦ _).trans (he₀ _ (n + 1) rfl))
  exact ⟨Φ, d, d', hd, hd₁, hd', hd₁'⟩

end

end HigherToposTheory
