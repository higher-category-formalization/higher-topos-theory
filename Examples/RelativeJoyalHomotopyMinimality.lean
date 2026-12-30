module

import HigherToposTheory.Chapter5.RelativeJoyalHomotopyMinimality
import HigherToposTheory.Chapter2.HomotopicMorphisms
import LeanFormalizations.Quasicategories.CategoricalEquivalences
import LeanFormalizations.Quasicategories.Isofibrations

/-!
# Examples: raw Joyal relative homotopies and the minimal-model relation

A product cylinder `B ⊗ T`, where `T ⟶ *` lifts against all monomorphisms, carries a raw Joyal
relative homotopy between any two maps `B ⟶ T` with the same restriction along `i`. We feed two
such homotopies into `isHomotopicRelOver_of_relativeLeftHomotopy`.

* `n = 0`: the two distinct vertices of `coherentIso` (empty boundary).
* Consequently the minimal model of `coherentIso` does not contain both vertices
  (`eq_of_relativeLeftHomotopy_of_range_le_minimalModel`).
* Contrast: the two vertices of `N([1])` admit no raw Joyal homotopy relative to `∂Δ⁰`.
* `n = 1`: in the simplicial set `labels` of Boolean labels on edges, two distinct edges of
  `Δ¹` with the same nonempty boundary `∂Δ¹`. The labelling `labels` and the edges follow the
  native control on Hub #4091.

`labels` is not minimal, so the conclusion is the relation `σ ∼ σ'`, not equality.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory HigherToposTheory.RelativeJoyalHomotopyMinimality
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace RelativeJoyalHomotopyMinimalityExamples

noncomputable section

universe u

/-- If `T ⟶ *` lifts against monomorphisms, the product cylinder `B ⊗ T` gives a raw relative
left homotopy between two maps `B ⟶ T` agreeing along `i`. -/
private theorem relativeLeftHomotopy_of_rlp {A B T : SSet.{u}}
    (hT : (monomorphisms SSet.{u}).rlp (terminal.from T)) {i : A ⟶ B} {a : A ⟶ T}
    {f g : B ⟶ T} (hf : i ≫ f = a) (hg : i ≫ g = a) :
    CoherentBoundaryHomotopy.RelativeLeftHomotopy SSet.categoricalEquivalences i a f g := by
  let P : Precylinder B :=
    { I := B ⊗ T, i₀ := lift (𝟙 B) f, i₁ := lift (𝟙 B) g, π := fst B T }
  have hπ : (monomorphisms SSet.{u}).rlp (fst B T) :=
    (monomorphisms SSet.{u}).rlp.of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct B T) terminalIsTerminal).flip hT
  refine ⟨P, lift i a, ⟨snd B T, by simp [P], by simp [P]⟩,
    categoricalEquivalence_of_rlp_monomorphisms hπ, ?_, ?_, by simp⟩
  · apply CartesianMonoidalCategory.hom_ext <;> simp [P, hf]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [P, hg]

/-! ### `n = 0`: the two vertices of the walking coherent isomorphism -/

private theorem boundary_zero_hom_ext {Y : SSet.{u}} (f g : (∂Δ[0] : SSet.{u}) ⟶ Y) : f = g := by
  apply SSet.hom_ext
  intro m
  ext x
  exact absurd (fun _ ↦ ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) x.property

instance : (coherentIso.{u}).KanComplex := coherentIso_kanComplex

-- The distinct vertices `x₀ ≠ x₁` of `coherentIso` are related by `σ ∼ σ'` relative to `∂Δ⁰`.
example : SSet.yonedaEquiv.symm coherentIso.x₀.{u} ≠ SSet.yonedaEquiv.symm coherentIso.x₁ ∧
    IsHomotopicRelBoundary (terminal.from coherentIso.{u})
      (SSet.yonedaEquiv.symm coherentIso.x₀) (SSet.yonedaEquiv.symm coherentIso.x₁) := by
  refine ⟨fun h ↦ coherentIso_x₀_ne_x₁ (SSet.yonedaEquiv.symm.injective h), ?_⟩
  exact isHomotopicRelBoundary_of_relativeLeftHomotopy
    (relativeLeftHomotopy_of_rlp coherentIso.rlp_terminal_from rfl
      (boundary_zero_hom_ext _ _))

/-- The minimal model of `coherentIso` cannot contain both vertices: they would be Joyal
homotopic relative to `∂Δ⁰` and hence equal. -/
example :
    let : InnerFibration (terminal.from coherentIso.{u}) :=
      (quasicategory_iff_innerFibration _).1 inferInstance
    ¬(Subcomplex.range (SSet.yonedaEquiv.symm coherentIso.x₀.{u}) ≤
        minimalModel (terminal.from coherentIso.{u}) ∧
      Subcomplex.range (SSet.yonedaEquiv.symm coherentIso.x₁.{u}) ≤
        minimalModel (terminal.from coherentIso.{u})) := by
  intro _ ⟨h₀, h₁⟩
  apply coherentIso_x₀_ne_x₁
  apply SSet.yonedaEquiv.symm.injective
  exact eq_of_relativeLeftHomotopy_of_range_le_minimalModel
    (relativeLeftHomotopy_of_rlp coherentIso.rlp_terminal_from rfl
      (boundary_zero_hom_ext _ _)) h₀ h₁

/-! ### Contrast: the two vertices of `N([1])` -/

/-- The vertex `k` of the nerve of `[1] = Fin 2`, as a map from `Δ⁰`. -/
abbrev arrowVertex (k : Fin 2) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2) :=
  SSet.yonedaEquiv.symm (nerveEquiv.symm k)

/-- The endpoints of the walking arrow `N([1])` admit no raw Joyal homotopy relative to `∂Δ⁰`:
by `isHomotopicRelBoundary_of_relativeLeftHomotopy`, the vertex edge of the resulting cylinder
would have an inverse `1 ⟶ 0` in `[1]`. -/
example : ¬CoherentBoundaryHomotopy.RelativeLeftHomotopy SSet.categoricalEquivalences
    (boundary 0).ι ((boundary 0).ι ≫ arrowVertex 0) (arrowVertex 0) (arrowVertex 1) := by
  intro h
  obtain ⟨F, h₀, h₁, -, hinv⟩ :=
    (isHomotopicRelOver_iff_of_isTerminal _ terminalIsTerminal _ _ _ _ _).1
      (isHomotopicRelBoundary_of_relativeLeftHomotopy h)
  let b : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨⟨inv, -, -⟩⟩ := hinv b
  have hs : (nerve (Fin 2)).δ 1 (cylinderEdge F b) = nerveEquiv.symm 0 := by
    rw [cylinderEdge_src, h₀]
    rfl
  have ht : (nerve (Fin 2)).δ 0 (cylinderEdge F b) = nerveEquiv.symm 1 := by
    rw [cylinderEdge_tgt, h₁]
    rfl
  rw [hs, ht] at inv
  obtain ⟨f, -⟩ := nerve.edgeMk_surjective inv
  exact absurd (leOfHom f) (by decide)

/-! ### `n = 1`: two edges of `labels` with the same boundary -/

/-- Boolean labels on the edges of `[n]`. -/
def labels : SSet.{0} where
  obj n := (⦋1⦌ ⟶ n.unop) → Bool
  map p := ↾fun l q ↦ l (q ≫ p.unop)
  map_id n := by
    ext f q
    change f (q ≫ 𝟙 n.unop) = f q
    rw [Category.comp_id]
  map_comp p q := by
    ext f r
    change f (r ≫ q.unop ≫ p.unop) = f ((r ≫ q.unop) ≫ p.unop)
    rw [Category.assoc]

/-- The map to `labels` classifying a labelling of edges. -/
def classify {Z : SSet.{0}} (l : Z _⦋1⦌ → Bool) : Z ⟶ labels where
  app _ := ↾fun z q ↦ l (Z.map q.op z)
  naturality _ _ p := by
    apply ConcreteCategory.hom_ext
    intro z
    funext q
    change l (Z.map q.op (Z.map p z)) = l (Z.map (q ≫ p.unop).op z)
    rw [← Functor.map_comp_apply]
    rfl

/-- The label of an edge. -/
def readLabel {Z : SSet.{0}} (f : Z ⟶ labels) (z : Z _⦋1⦌) : Bool :=
  f.app (op ⦋1⦌) z (𝟙 ⦋1⦌)

theorem read_classify {Z : SSet.{0}} (l : Z _⦋1⦌ → Bool) (z : Z _⦋1⦌) :
    readLabel (classify l) z = l z := by
  change l (Z.map (𝟙 ⦋1⦌).op z) = l z
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

theorem label_ext {Z : SSet.{0}} {s t : Z ⟶ labels}
    (h : ∀ z : Z _⦋1⦌, readLabel s z = readLabel t z) : s = t := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro z
  funext q
  have es := congrFun (ConcreteCategory.congr_hom (s.naturality q.op) z) (𝟙 ⦋1⦌)
  have et := congrFun (ConcreteCategory.congr_hom (t.naturality q.op) z) (𝟙 ⦋1⦌)
  change readLabel s (Z.map q.op z) = s.app n z (𝟙 ⦋1⦌ ≫ q) at es
  change readLabel t (Z.map q.op z) = t.app n z (𝟙 ⦋1⦌ ≫ q) at et
  rw [Category.id_comp] at es et
  exact es.symm.trans ((h _).trans et)

theorem comp_classify {Z W : SSet.{0}} (j : Z ⟶ W) (l : W _⦋1⦌ → Bool) :
    j ≫ classify l = classify (fun z ↦ l (j.app (op ⦋1⦌) z)) := by
  apply label_ext
  intro z
  change readLabel (classify l) (j.app (op ⦋1⦌) z) = _
  rw [read_classify, read_classify]

/-- Every map to `labels` extends along every monomorphism. -/
theorem rlp_labels : (monomorphisms SSet.{0}).rlp (terminal.from labels) := by
  intro U V j hj
  have : Mono j := hj
  constructor
  intro f _ _
  classical
  have hinj : Function.Injective (j.app (op ⦋1⦌)) :=
    (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app j).mp inferInstance _)
  let l (z : V _⦋1⦌) : Bool :=
    if h : ∃ a : U _⦋1⦌, j.app (op ⦋1⦌) a = z then readLabel f (Classical.choose h) else false
  refine ⟨⟨⟨classify l, label_ext fun z ↦ ?_, terminal.hom_ext _ _⟩⟩⟩
  change readLabel (classify l) (j.app (op ⦋1⦌) z) = readLabel f z
  rw [read_classify]
  have he : ∃ a : U _⦋1⦌, j.app (op ⦋1⦌) a = j.app (op ⦋1⦌) z := ⟨z, rfl⟩
  simp only [l, dite_eq_left he]
  exact congrArg (readLabel f) (hinj (Classical.choose_spec he))

/-- The label `true` exactly on the nondegenerate edge of `Δ¹`. -/
def edgeFlag (z : (Δ[1] : SSet.{0}) _⦋1⦌) : Bool := by
  classical
  exact decide (Function.Surjective (stdSimplex.asOrderHom z))

theorem edgeFlag_boundary (z : (∂Δ[1] : SSet.{0}) _⦋1⦌) :
    edgeFlag ((boundary 1).ι.app (op ⦋1⦌) z) = false :=
  decide_eq_false z.property

/-- All edges labelled `false`. -/
def σ₀ : (Δ[1] : SSet.{0}) ⟶ labels := classify fun _ ↦ false

/-- Only the nondegenerate edge labelled `true`. -/
def σ₁ : (Δ[1] : SSet.{0}) ⟶ labels := classify edgeFlag

theorem boundary_σ₁ : (boundary 1).ι ≫ σ₁ = (boundary 1).ι ≫ σ₀ := by
  rw [σ₁, σ₀, comp_classify, comp_classify]
  congr 1
  funext z
  exact edgeFlag_boundary z

theorem σ₀_ne_σ₁ : σ₀ ≠ σ₁ := by
  intro h
  let e : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have eq := congrArg (fun j ↦ readLabel j e) h
  have hs : Function.Surjective (stdSimplex.asOrderHom e) := fun x ↦ ⟨x, rfl⟩
  simp only [σ₀, σ₁, read_classify, edgeFlag, decide_eq_true hs] at eq
  exact Bool.false_ne_true eq

instance : labels.KanComplex :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ j hj ↦ rlp_labels j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj))

-- Two distinct edges with the same nonempty boundary are related by `σ ∼ σ'` relative to `∂Δ¹`.
example : σ₀ ≠ σ₁ ∧ Nonempty ((∂Δ[1] : SSet.{0}) _⦋0⦌) ∧
    IsHomotopicRelBoundary (terminal.from labels) σ₀ σ₁ :=
  ⟨σ₀_ne_σ₁, ⟨⟨stdSimplex.obj₀Equiv.symm 0, fun h ↦ by
      obtain ⟨w, hk⟩ := h 1
      rw [Subsingleton.elim (α := Fin 1) w 0] at hk
      exact absurd hk (by change ¬(0 : Fin 2) = 1; decide)⟩⟩,
    isHomotopicRelBoundary_of_relativeLeftHomotopy
      (relativeLeftHomotopy_of_rlp rlp_labels rfl boundary_σ₁)⟩

end

end RelativeJoyalHomotopyMinimalityExamples
