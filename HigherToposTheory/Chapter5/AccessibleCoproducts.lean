module

public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability
public import HigherToposTheory.Chapter5.IndObjects
import HigherToposTheory.Chapter1.AccessibleSubcategoryCriterion
import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.DiagramDecompositionColimitComparison
import HigherToposTheory.Chapter4.DiagramDecompositionExtension
import HigherToposTheory.Chapter4.DiagramDecompositionSubcomplexLifts
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.SmallSubcomplexIndex
import HigherToposTheory.Chapter5.CompactYonedaInInd
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import HigherToposTheory.Chapter5.SmallFilteredPosets
import all HigherToposTheory.Chapter2.RightMappingComparison
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import all HigherToposTheory.Chapter5.IndKanExtension
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer

/-!
# Accessibility of small coproducts of ∞-categories

This module formalizes [HTT Lemma 5.4.7.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=467)
(April 9, 2017, printed p. 449), together with the `Ind_κ`-presentation predicate of
[HTT Definition 5.4.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=441)
(printed p. 423) and its comparison to the Book's canonical compact-generation predicate
`IsKappaAccessibleQuasicategory` / `IsAccessibleQuasicategory`:

* **Coproduct decomposition in `SSet.{max u v}`**: every simplex of `∐ C` lies in a unique
  summand `C α`, and the summand index is invariant under all simplicial operators. Consequently,
  any map from a connected simplicial set — in particular any standard simplex, inner horn,
  non-empty join, right cone, or `κ`-filtered simplicial set — factors uniquely through a single
  summand `Sigma.ι C α`.
* **Quasicategory, mapping-space, and local-smallness stability**: `∐ C` is a quasicategory
  (`quasicategory_sigmaObj`), each `Sigma.ι C α` induces an isomorphism on right mapping spaces
  while cross-summand mapping spaces are empty, so
  `IsLocallySmallQuasicategory.{u, max u v} (∐ C) ↔ ∀ α, IsLocallySmallQuasicategory.{u, max u v} (C α)`.
* **Filtered colimits and compact objects in coproducts**: for any non-empty shape `K`,
  `Sigma.ι C α` induces an isomorphism of undercategories and hence preserves and reflects colimit
  diagrams (`isColimitDiagram_comp_sigma_ι_iff`). Since every `κ`-filtered simplicial set is
  non-empty and connected, `HasSmallKappaFilteredColimits (∐ C) κ` holds iff `κ.IsRegular` and
  every summand has small `κ`-filtered colimits, and `κ`-compactness of `(Sigma.ι C α)(x)` in
  `∐ C` is equivalent to `κ`-compactness of `x` in `C α`.
* **HTT Proposition 5.4.2.9 at arbitrary ambient universe `SSet.{max u v}`**:
  `IsKappaAccessibleQuasicategory.of_hasSharpCardinalBound_general` raises the accessibility rank
  of any locally `u`-small `κ`-accessible quasicategory in `SSet.{max u v}` to any regular
  cardinal `τ : Cardinal.{u}` with `HasSharpCardinalBound κ τ`.
* **HTT Lemma 5.4.7.1**: for any small indexing type `A : Type u` (including empty `A`) and any
  family `C : A → SSet.{max u v}` of quasicategories,
  - at any fixed regular cardinal `κ : Cardinal.{u}`:
    `IsKappaAccessibleQuasicategory.{max u v, u, u} (∐ C) κ ↔ ∀ α, IsKappaAccessibleQuasicategory.{max u v, u, u} (C α) κ`
    (`isKappaAccessibleQuasicategory_sigmaObj_iff`);
  - without fixing a uniform cardinal (allowing arbitrary varying regular cardinals `κ_α` across
    `α : A`):
    `IsAccessibleQuasicategory.{u, max u v} (∐ C) ↔ ∀ α, IsAccessibleQuasicategory.{u, max u v} (C α)`
    (`isAccessibleQuasicategory_sigmaObj_iff`).
* **HTT Definition 5.4.2.1 (`IsIndKappaAccessible`, `IsIndAccessible`)**: the literal
  `Ind_κ`-presentation predicates using `indObjects` (Definition 5.3.5.1), together with
  `isKappaAccessibleQuasicategory_indObjects`, `IsIndKappaAccessible.isKappaAccessibleQuasicategory`,
  and `IsIndAccessible.isAccessibleQuasicategory` (HTT Proposition 5.4.2.2(1)⇒(3)).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Cardinal CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Degreewise decomposition and connectivity into simplicial coproducts -/

section SigmaDecomposition

variable {A : Type u} (C : A → SSet.{max u v})

private def sigmaObjColimitCofan (d : SimplexCategoryᵒᵖ) :
    IsColimit (Cofan.mk ((∐ C).obj d) fun α ↦ (Sigma.ι C α).app d) :=
  Cofan.IsColimit.mk _
    (fun s ↦ (isColimitOfPreserves ((evaluation _ _).obj d) (coproductIsCoproduct C)).desc
      { pt := s.pt
        ι := Discrete.natTrans fun j ↦ s.inj j.as })
    (fun s α ↦ (isColimitOfPreserves ((evaluation _ _).obj d) (coproductIsCoproduct C)).fac
      { pt := s.pt
        ι := Discrete.natTrans fun j ↦ s.inj j.as } ⟨α⟩)
    (fun s m hm ↦ (isColimitOfPreserves ((evaluation _ _).obj d) (coproductIsCoproduct C)).uniq
      { pt := s.pt
        ι := Discrete.natTrans fun j ↦ s.inj j.as } m (fun j ↦ hm j.as))

private def sigmaTypeColimitCofan (d : SimplexCategoryᵒᵖ) :
    IsColimit (Cofan.mk (Σ α : A, (C α).obj d)
      fun α ↦ TypeCat.ofHom fun x ↦ (⟨α, x⟩ : Σ α, (C α).obj d)) :=
  Cofan.IsColimit.mk _
    (fun s ↦ TypeCat.ofHom fun z : Σ α : A, (C α).obj d ↦ s.inj z.1 z.2)
    (fun _ _ ↦ rfl)
    (fun s m hm ↦ by
      apply ConcreteCategory.hom_ext
      rintro ⟨α, x⟩
      exact ConcreteCategory.congr_hom (hm α) x)

/-- Degreewise identification of a simplicial coproduct `∐ C` with the dependent sum of the
summand simplex sets. -/
def sigmaObjEquiv (d : SimplexCategoryᵒᵖ) :
    (∐ C).obj d ≃ Σ α : A, (C α).obj d :=
  ((sigmaObjColimitCofan C d).coconePointUniqueUpToIso (sigmaTypeColimitCofan C d)).toEquiv

@[simp]
theorem sigmaObjEquiv_ι (d : SimplexCategoryᵒᵖ) (α : A) (x : (C α).obj d) :
    sigmaObjEquiv C d ((Sigma.ι C α).app d x) = ⟨α, x⟩ := by
  unfold sigmaObjEquiv
  exact ConcreteCategory.congr_hom
    (IsColimit.comp_coconePointUniqueUpToIso_hom
      (sigmaObjColimitCofan C d) (sigmaTypeColimitCofan C d) (Discrete.mk α)) x

@[simp]
theorem sigmaObjEquiv_symm_mk (d : SimplexCategoryᵒᵖ) (α : A) (x : (C α).obj d) :
    (sigmaObjEquiv C d).symm ⟨α, x⟩ = (Sigma.ι C α).app d x :=
  (sigmaObjEquiv C d).injective (by rw [Equiv.apply_symm_apply, sigmaObjEquiv_ι])

/-- The summand index of a simplex in `∐ C`. -/
@[expose] def sigmaComp (d : SimplexCategoryᵒᵖ) (x : (∐ C).obj d) : A :=
  (sigmaObjEquiv C d x).1

@[simp]
theorem sigmaComp_ι (d : SimplexCategoryᵒᵖ) (α : A) (x : (C α).obj d) :
    sigmaComp C d ((Sigma.ι C α).app d x) = α := by
  simp [sigmaComp]

theorem sigmaObjEquiv_map {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d') (x : (∐ C).obj d) :
    sigmaObjEquiv C d' ((∐ C).map f x) =
      ⟨(sigmaObjEquiv C d x).1, (C (sigmaObjEquiv C d x).1).map f (sigmaObjEquiv C d x).2⟩ := by
  obtain ⟨⟨α, y⟩, rfl⟩ := (sigmaObjEquiv C d).symm.surjective x
  have h1 : sigmaObjEquiv C d ((Sigma.ι C α).app d y) = ⟨α, y⟩ := sigmaObjEquiv_ι C d α y
  rw [sigmaObjEquiv_symm_mk]
  have hNat := ConcreteCategory.congr_hom ((Sigma.ι C α).naturality f) y
  have hL : sigmaObjEquiv C d' ((∐ C).map f ((Sigma.ι C α).app d y)) = ⟨α, (C α).map f y⟩ := by
    change sigmaObjEquiv C d' (((Sigma.ι C α).app d ≫ (∐ C).map f) y) = _
    rw [← hNat]
    exact sigmaObjEquiv_ι C d' α ((C α).map f y)
  rw [hL]
  generalize sigmaObjEquiv C d ((Sigma.ι C α).app d y) = p at h1 ⊢
  subst h1
  rfl

@[simp]
theorem sigmaComp_map {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d') (x : (∐ C).obj d) :
    sigmaComp C d' ((∐ C).map f x) = sigmaComp C d x := by
  simp [sigmaComp, sigmaObjEquiv_map]

theorem sigma_ι_app_injective (d : SimplexCategoryᵒᵖ) (α : A) :
    Function.Injective ((Sigma.ι C α).app d) := by
  intro x y h
  have h' := congrArg (sigmaObjEquiv C d) h
  rw [sigmaObjEquiv_ι, sigmaObjEquiv_ι] at h'
  exact eq_of_heq (Sigma.mk.inj h').2

instance mono_sigma_ι (α : A) : Mono (Sigma.ι C α) := by
  have : ∀ d, Mono ((Sigma.ι C α).app d) := fun d ↦
    (mono_iff_injective _).2 (sigma_ι_app_injective C d α)
  exact NatTrans.mono_of_mono_app (Sigma.ι C α)

theorem sigma_ι_app_ne {d : SimplexCategoryᵒᵖ} {α β : A} (hαβ : α ≠ β)
    (x : (C α).obj d) (y : (C β).obj d) :
    (Sigma.ι C α).app d x ≠ (Sigma.ι C β).app d y := by
  intro h
  have h' := congrArg (sigmaComp C d) h
  rw [sigmaComp_ι, sigmaComp_ι] at h'
  exact hαβ h'

private theorem eqToHom_sigma_ι {α β : A} (h : β = α) :
    eqToHom (congrArg C h) ≫ Sigma.ι C α = Sigma.ι C β := by
  subst h; simp

/-- Any map `g : K ⟶ ∐ C` whose vertices all land in summand `α` factors uniquely through
`Sigma.ι C α`. -/
theorem existsUnique_factor_sigma_ι {K : SSet.{max u v}} (g : K ⟶ ∐ C) (α : A)
    (h : ∀ k : K _⦋0⦌, sigmaComp C (op ⦋0⦌) (g.app (op ⦋0⦌) k) = α) :
    ∃! g₀ : K ⟶ C α, g₀ ≫ Sigma.ι C α = g := by
  have hAll (d : SimplexCategoryᵒᵖ) (x : K.obj d) : sigmaComp C d (g.app d x) = α := by
    let v : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop 0
    have hNat := ConcreteCategory.congr_hom (g.naturality v.op) x
    calc
      sigmaComp C d (g.app d x)
          = sigmaComp C (op ⦋0⦌) ((∐ C).map v.op (g.app d x)) := (sigmaComp_map C v.op _).symm
      _ = sigmaComp C (op ⦋0⦌) (g.app (op ⦋0⦌) (K.map v.op x)) := by
            congr 1; exact hNat.symm
      _ = α := h (K.map v.op x)
  have hCastMk (e : SimplexCategoryᵒᵖ) (p : Σ β : A, (C β).obj e) (hp : p.1 = α) :
      (⟨α, cast (congrArg (fun β ↦ (C β).obj e) hp) p.2⟩ : Σ β : A, (C β).obj e) = p := by
    rcases p with ⟨β, y⟩
    dsimp only at hp
    subst hp
    rfl
  have hEq (e : SimplexCategoryᵒᵖ) (z : K.obj e) :
      (Sigma.ι C α).app e
        (cast (congrArg (fun β ↦ (C β).obj e) (hAll e z))
          (sigmaObjEquiv C e (g.app e z)).2) = g.app e z := by
    rw [← sigmaObjEquiv_symm_mk]
    have hPair : (⟨α, cast (congrArg (fun β ↦ (C β).obj e) (hAll e z))
        (sigmaObjEquiv C e (g.app e z)).2⟩ : Σ β : A, (C β).obj e) =
        sigmaObjEquiv C e (g.app e z) :=
      hCastMk e (sigmaObjEquiv C e (g.app e z)) (hAll e z)
    rw [hPair, Equiv.symm_apply_apply]
  let g₀ : K ⟶ C α :=
    { app d := TypeCat.ofHom fun x ↦
        cast (congrArg (fun β ↦ (C β).obj d) (hAll d x)) (sigmaObjEquiv C d (g.app d x)).2
      naturality d d' f := by
        apply ConcreteCategory.hom_ext
        intro x
        apply sigma_ι_app_injective C d' α
        have hL : (Sigma.ι C α).app d'
            (cast (congrArg (fun β ↦ (C β).obj d') (hAll d' (K.map f x)))
              (sigmaObjEquiv C d' (g.app d' (K.map f x))).2) = g.app d' (K.map f x) :=
          hEq d' (K.map f x)
        have hR : (Sigma.ι C α).app d'
            ((C α).map f (cast (congrArg (fun β ↦ (C β).obj d) (hAll d x))
              (sigmaObjEquiv C d (g.app d x)).2)) = (∐ C).map f (g.app d x) := by
          have h1 : (Sigma.ι C α).app d' ((C α).map f (cast (congrArg (fun β ↦ (C β).obj d) (hAll d x))
              (sigmaObjEquiv C d (g.app d x)).2)) =
              (∐ C).map f ((Sigma.ι C α).app d (cast (congrArg (fun β ↦ (C β).obj d) (hAll d x))
                (sigmaObjEquiv C d (g.app d x)).2)) := by
            simp
          rw [h1, hEq d x]
        change (Sigma.ι C α).app d'
            (cast (congrArg (fun β ↦ (C β).obj d') (hAll d' (K.map f x)))
              (sigmaObjEquiv C d' (g.app d' (K.map f x))).2) =
          (Sigma.ι C α).app d'
            ((C α).map f (cast (congrArg (fun β ↦ (C β).obj d) (hAll d x))
              (sigmaObjEquiv C d (g.app d x)).2))
        rw [hL, hR]
        exact ConcreteCategory.congr_hom (g.naturality f) x }
  have hg₀ : g₀ ≫ Sigma.ι C α = g := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    exact hEq d x
  exact ⟨g₀, hg₀, fun g₁ hg₁ ↦ (cancel_mono (Sigma.ι C α)).1 (hg₁.trans hg₀.symm)⟩

theorem sigmaComp_eq_of_edge {x y : (∐ C) _⦋0⦌} (e : (∐ C).Edge x y) :
    sigmaComp C (op ⦋0⦌) x = sigmaComp C (op ⦋0⦌) y := by
  calc
    sigmaComp C (op ⦋0⦌) x
        = sigmaComp C (op ⦋0⦌) ((∐ C).δ (1 : Fin 2) e.edge) := by rw [e.src_eq]
    _ = sigmaComp C (op ⦋1⦌) e.edge := sigmaComp_map C (SimplexCategory.δ 1).op e.edge
    _ = sigmaComp C (op ⦋0⦌) ((∐ C).δ (0 : Fin 2) e.edge) :=
          (sigmaComp_map C (SimplexCategory.δ 0).op e.edge).symm
    _ = sigmaComp C (op ⦋0⦌) y := by rw [e.tgt_eq]

theorem sigmaComp_eq_of_map_edge {K : SSet.{max u v}} (g : K ⟶ ∐ C) {x y : K _⦋0⦌}
    (e : K.Edge x y) :
    sigmaComp C (op ⦋0⦌) (g.app (op ⦋0⦌) x) = sigmaComp C (op ⦋0⦌) (g.app (op ⦋0⦌) y) :=
  sigmaComp_eq_of_edge C (e.map g)

theorem sigmaComp_eq_of_homotopyCategory_hom {x y : (∐ C) _⦋0⦌}
    (m : SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y) :
    sigmaComp C (op ⦋0⦌) x = sigmaComp C (op ⦋0⦌) y := by
  suffices h : ∀ {a b : (∐ C).HomotopyCategory} (_ : a ⟶ b),
      sigmaComp C (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv a) =
        sigmaComp C (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv b) from h m
  intro a b m
  induction m using SSet.HomotopyCategory.hom_rec with
  | homMk e => exact sigmaComp_eq_of_edge C e
  | comp _ _ h₁ h₂ => exact h₁.trans h₂

/-- Every map from a standard simplex into `∐ C` sends all vertices to the same summand. -/
theorem sigmaComp_stdSimplex_const {n : ℕ} (g : (Δ[n] : SSet.{max u v}) ⟶ ∐ C)
    (v : (Δ[n] : SSet.{max u v}) _⦋0⦌) :
    sigmaComp C (op ⦋0⦌) (g.app (op ⦋0⦌) v) =
      sigmaComp C (op ⦋0⦌) (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  let i : Fin (n + 1) := stdSimplex.obj₀Equiv v
  let e : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom
    ⟨fun j ↦ if j = 0 then (0 : Fin (n + 1)) else i, fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all⟩
  let edge : (Δ[n] : SSet.{max u v}).Edge (stdSimplex.obj₀Equiv.symm 0) v :=
    Edge.mk (stdSimplex.objEquiv.symm e)
      (by
        apply stdSimplex.objEquiv.injective
        ext j; fin_cases j; rfl)
      (by
        apply stdSimplex.objEquiv.injective
        ext j; fin_cases j
        change ((SimplexCategory.δ (0 : Fin 2) ≫ e).toOrderHom 0 : ℕ) =
          ((stdSimplex.objEquiv v).toOrderHom 0 : ℕ)
        rfl)
  exact (sigmaComp_eq_of_map_edge C g edge).symm

/-- Every map from a join `K ⋆ L` with both `K` and `L` non-empty into `∐ C` sends all vertices
to the same summand. -/
theorem sigmaComp_join_const {K L : SSet.{max u v}}
    (g : simplicialJoin K L ⟶ ∐ C) (k₀ : K _⦋0⦌) (l₀ : L _⦋0⦌)
    (v : (simplicialJoin K L) _⦋0⦌) :
    sigmaComp C (op ⦋0⦌) (g.app (op ⦋0⦌) v) =
      sigmaComp C (op ⦋0⦌) (g.app (op ⦋0⦌) ((simplicialJoinInr K L).app (op ⦋0⦌) l₀)) := by
  have hEdge (k : K _⦋0⦌) (l : L _⦋0⦌) :
      sigmaComp C (op ⦋0⦌) (g.app (op ⦋0⦌) ((simplicialJoinInl K L).app (op ⦋0⦌) k)) =
        sigmaComp C (op ⦋0⦌) (g.app (op ⦋0⦌) ((simplicialJoinInr K L).app (op ⦋0⦌) l)) := by
    let s : (Δ[1] : SSet.{max u v}) ⟶ simplicialJoin K L :=
      (simplicialJoinStdIso 0 0).inv ≫ simplicialJoinBifunctor.map (SSet.const k ×ₘ SSet.const l)
    have h0 : s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (simplicialJoinInl K L).app (op ⦋0⦌) k := by
      have hInl : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
            (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{max u v}) Δ[0] := by
        apply (Iso.comp_inv_eq _).2
        rw [simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        ext j; fin_cases j; rfl
      have hComp : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
            (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ≫ s =
          SSet.const k ≫ simplicialJoinInl K L := by
        dsimp only [s]
        rw [← Category.assoc, hInl, simplicialJoinInl_naturality]
      have := congrArg SSet.yonedaEquiv hComp
      simpa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using this
    have h1 : s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        (simplicialJoinInr K L).app (op ⦋0⦌) l := by
      have hInr : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
            (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{max u v}) Δ[0] := by
        apply (Iso.comp_inv_eq _).2
        rw [simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        ext j; fin_cases j; rfl
      have hComp : (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
            (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) ≫ s =
          SSet.const l ≫ simplicialJoinInr K L := by
        dsimp only [s]
        rw [← Category.assoc, hInr, simplicialJoinInr_naturality]
      have := congrArg SSet.yonedaEquiv hComp
      simpa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using this
    have hConst := sigmaComp_stdSimplex_const C (s ≫ g) (stdSimplex.obj₀Equiv.symm 1)
    change sigmaComp C (op ⦋0⦌) (g.app (op ⦋0⦌) (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) =
      sigmaComp C (op ⦋0⦌) (g.app (op ⦋0⦌) (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) at hConst
    rw [h0, h1] at hConst
    exact hConst.symm
  rcases simplicialJoin_vertex_mem_range K L v with ⟨k, rfl⟩ | ⟨l, rfl⟩
  · exact hEdge k l₀
  · exact (hEdge k₀ l).symm.trans (hEdge k₀ l₀)

private theorem simplicialRightConeVertex_eq (K : SSet.{w}) :
    simplicialRightConeVertex K =
      (simplicialJoinInr K (Δ[0] : SSet.{w})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
  change (simplicialJoinInr K (Δ[0] : SSet.{w})).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = _
  congr 1
  apply stdSimplex.objEquiv.injective
  ext j
  exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem sigmaComp_rightCone_inl {K : SSet.{max u v}}
    (c : simplicialRightCone K ⟶ ∐ C) (k : K _⦋0⦌) :
    sigmaComp C (op ⦋0⦌) ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) =
      sigmaComp C (op ⦋0⦌) (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
  have h := sigmaComp_join_const C (K := K) (L := (Δ[0] : SSet.{max u v}))
    c k (stdSimplex.obj₀Equiv.symm 0)
    ((simplicialJoinInl K (Δ[0] : SSet.{max u v})).app (op ⦋0⦌) k)
  rw [simplicialRightConeVertex_eq]
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Every map from a right cone `K▷` (even for empty `K`) into `∐ C` factors uniquely through the
summand of its cone vertex. -/
theorem existsUnique_factor_sigma_ι_rightCone {K : SSet.{max u v}}
    (c : simplicialRightCone K ⟶ ∐ C) :
    ∃! c₀ : simplicialRightCone K ⟶
        C (sigmaComp C (op ⦋0⦌) (c.app (op ⦋0⦌) (simplicialRightConeVertex K))),
      c₀ ≫ Sigma.ι C _ = c := by
  let α := sigmaComp C (op ⦋0⦌) (c.app (op ⦋0⦌) (simplicialRightConeVertex K))
  apply existsUnique_factor_sigma_ι C c α
  intro v
  rcases simplicialJoin_vertex_mem_range K (Δ[0] : SSet.{max u v}) v with ⟨k, hk⟩ | ⟨l, hl'⟩
  · rw [← hk]
    exact sigmaComp_rightCone_inl C c k
  · have hl : l = stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.objEquiv.injective
      ext j
      exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    have hv : v = simplicialRightConeVertex K := by
      rw [simplicialRightConeVertex_eq, ← hl]
      exact hl'.symm
    rw [hv]

/-- Every `κ`-filtered simplicial set has at least one vertex (by extending the empty diagram). -/
theorem IsKappaFiltered.nonempty_vertices {K : SSet.{w}} {κ : Cardinal.{v}}
    (hK : IsKappaFiltered K κ) : Nonempty (K _⦋0⦌) := by
  have hEmpty : HasCardinalLT (⊥_ SSet.{w}).N κ := by
    rw [HasCardinalLT]
    have hE : IsEmpty (⊥_ SSet.{w}).N := ⟨fun x ↦
      ((initial.to ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty.{w + 1})).app
        (op ⦋x.dim⦌) x.simplex).elim⟩
    have hZero : Cardinal.mk (⊥_ SSet.{w}).N = 0 := Cardinal.mk_eq_zero _
    rw [hZero, Cardinal.lift_zero]
    have h0lt : (0 : Cardinal.{v}) < κ := lt_of_lt_of_le Cardinal.aleph0_pos hK.2.1.aleph0_le
    simpa using Cardinal.lift_lt.{v, w}.2 h0lt
  obtain ⟨g, _⟩ := hK.2.2 hEmpty (initial.to K)
  exact ⟨g.app (op ⦋0⦌) (simplicialRightConeVertex (⊥_ SSet.{w}))⟩

private theorem finite_nonDegenerate_twoPoints :
    Finite (∐ (fun _ : ULift.{w} Bool ↦ (Δ[0] : SSet.{w}))).N := by
  let D : ULift.{w} Bool → SSet.{w} := fun _ ↦ (Δ[0] : SSet.{w})
  let S : SSet.{w} := ∐ D
  have hDeg (n : ℕ) (s : S _⦋n + 1⦌) : s ∈ S.degenerate (n + 1) := by
    obtain ⟨⟨b, a⟩, rfl⟩ := (sigmaObjEquiv.{w, w} D (op ⦋n + 1⦌)).symm.surjective s
    rw [sigmaObjEquiv_symm_mk]
    let p : ⦋n + 1⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0
    have hpEpi : Epi p := by
      rw [SimplexCategory.epi_iff_surjective]
      intro j; exact ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
    have hPt : (Δ[0] : SSet.{w}).map p.op (stdSimplex.obj₀Equiv.symm 0) = a := by
      apply stdSimplex.objEquiv.injective
      ext j
      exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    rw [← hPt]
    have hNat := ConcreteCategory.congr_hom ((Sigma.ι D b).naturality p.op)
      (stdSimplex.obj₀Equiv.symm 0)
    change ((D b).map p.op ≫ (Sigma.ι D b).app (op ⦋n + 1⦌)) _ ∈ _
    rw [hNat]
    exact (S.mem_degenerate_iff _).2 ⟨0, Nat.zero_lt_succ n, p, hpEpi,
      (Sigma.ι D b).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0), rfl⟩
  have hZero : ∀ x : S.N, x.dim = 0 := by
    intro x
    have haux : ∀ (d : ℕ) (s : S _⦋d⦌), s ∈ S.nonDegenerate d → d = 0 := by
      rintro (_ | n) s hs
      · rfl
      · exact (hs (hDeg n s)).elim
    exact haux x.dim x.simplex x.nonDegenerate
  have hFin0 : Finite (S _⦋0⦌) := by
    refine Finite.of_surjective
      (fun b : Bool ↦ (Sigma.ι D (ULift.up b)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ?_
    intro s
    obtain ⟨⟨⟨b⟩, a⟩, rfl⟩ := (sigmaObjEquiv.{w, w} D (op ⦋0⦌)).symm.surjective s
    refine ⟨b, ?_⟩
    rw [sigmaObjEquiv_symm_mk]
    dsimp only
    congr 1
    apply stdSimplex.obj₀Equiv.injective
    exact Subsingleton.elim (α := Fin 1) _ _
  refine Finite.of_injective
    (fun x : S.N ↦ cast (congrArg (fun k ↦ S _⦋k⦌) (hZero x)) x.simplex) ?_
  intro x y hxy
  obtain ⟨dx, ⟨sx, hsx⟩, rfl⟩ := SSet.N.mk_surjective x
  obtain ⟨dy, ⟨sy, hsy⟩, rfl⟩ := SSet.N.mk_surjective y
  have hdx : dx = 0 := hZero (SSet.N.mk sx hsx)
  have hdy : dy = 0 := hZero (SSet.N.mk sy hsy)
  subst hdx hdy
  dsimp only at hxy
  cases hxy
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Any two vertices of a `κ`-filtered simplicial set map to the same summand of `∐ C`. -/
theorem sigmaComp_eq_of_isKappaFiltered {K : SSet.{max u v}} {κ : Cardinal.{w}}
    (hK : IsKappaFiltered K κ) (p : K ⟶ ∐ C) (x y : K _⦋0⦌) :
    sigmaComp C (op ⦋0⦌) (p.app (op ⦋0⦌) x) = sigmaComp C (op ⦋0⦌) (p.app (op ⦋0⦌) y) := by
  let D : ULift.{max u v} Bool → SSet.{max u v} := fun _ ↦ (Δ[0] : SSet.{max u v})
  let S : SSet.{max u v} := ∐ D
  have hSfin : Finite S.N := finite_nonDegenerate_twoPoints.{max u v}
  have hS : HasCardinalLT S.N κ := by
    rw [HasCardinalLT]
    have hlt : Cardinal.mk S.N < Cardinal.aleph0 := Cardinal.lt_aleph0_of_finite S.N
    exact lt_of_lt_of_le (Cardinal.lift_lt.2 hlt)
      (by simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.2 hK.2.1.aleph0_le)
  let q : S ⟶ K := Limits.Sigma.desc fun b : ULift.{max u v} Bool ↦
    if b.down then SSet.const x else SSet.const y
  obtain ⟨g, hg⟩ := hK.2.2 hS q
  let ix : S _⦋0⦌ := (Sigma.ι D (ULift.up true)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let iy : S _⦋0⦌ := (Sigma.ι D (ULift.up false)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have hx : (simplicialRightConeDiagram.app S ≫ g).app (op ⦋0⦌) ix = x := by
    rw [hg]
    change (Sigma.ι D (ULift.up true) ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x
    simp [q, SSet.const_app]
  have hy : (simplicialRightConeDiagram.app S ≫ g).app (op ⦋0⦌) iy = y := by
    rw [hg]
    change (Sigma.ι D (ULift.up false) ≫ q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = y
    simp [q, SSet.const_app]
  have h1 := sigmaComp_rightCone_inl C (g ≫ p) ix
  have h2 := sigmaComp_rightCone_inl C (g ≫ p) iy
  have h1' : sigmaComp C (op ⦋0⦌) (p.app (op ⦋0⦌) x) =
      sigmaComp C (op ⦋0⦌) ((g ≫ p).app (op ⦋0⦌) (simplicialRightConeVertex S)) := by
    have hL : (simplicialRightConeDiagram.app S ≫ g ≫ p).app (op ⦋0⦌) ix = p.app (op ⦋0⦌) x := by
      change p.app (op ⦋0⦌) ((simplicialRightConeDiagram.app S ≫ g).app (op ⦋0⦌) ix) = _
      rw [hx]
    rwa [hL] at h1
  have h2' : sigmaComp C (op ⦋0⦌) (p.app (op ⦋0⦌) y) =
      sigmaComp C (op ⦋0⦌) ((g ≫ p).app (op ⦋0⦌) (simplicialRightConeVertex S)) := by
    have hL : (simplicialRightConeDiagram.app S ≫ g ≫ p).app (op ⦋0⦌) iy = p.app (op ⦋0⦌) y := by
      change p.app (op ⦋0⦌) ((simplicialRightConeDiagram.app S ≫ g).app (op ⦋0⦌) iy) = _
      rw [hy]
    rwa [hL] at h2
  exact h1'.trans h2'.symm

/-- Every diagram `p : K ⟶ ∐ C` from a `κ`-filtered simplicial set factors uniquely through a
unique summand `Sigma.ι C α`. -/
theorem exists_factor_sigma_ι_of_isKappaFiltered {K : SSet.{max u v}} {κ : Cardinal.{w}}
    (hK : IsKappaFiltered K κ) (p : K ⟶ ∐ C) :
    ∃ (α : A) (p₀ : K ⟶ C α), p₀ ≫ Sigma.ι C α = p := by
  obtain ⟨k₀⟩ := hK.nonempty_vertices
  let α := sigmaComp C (op ⦋0⦌) (p.app (op ⦋0⦌) k₀)
  obtain ⟨p₀, hp₀, _⟩ := existsUnique_factor_sigma_ι C p α
    (fun k ↦ sigmaComp_eq_of_isKappaFiltered C hK p k k₀)
  exact ⟨α, p₀, hp₀⟩

/-- A small coproduct of quasicategories is a quasicategory. -/
instance quasicategory_sigmaObj [∀ α : A, (C α).Quasicategory] : (∐ C).Quasicategory where
  hornFilling' n i f h0 hn := by
    have h0ne : (0 : Fin (n + 3)) ≠ i := ne_of_lt h0
    have hlastNe : Fin.last (n + 2) ≠ i := ne_of_gt hn
    have h0neLast : (0 : Fin (n + 3)) ≠ Fin.last (n + 2) := ne_of_lt (lt_trans h0 hn)
    have hmemPt (j : Fin (n + 3)) :
        stdSimplex.obj₀Equiv.symm j ∈ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{max u v}).Subcomplex).obj (op ⦋0⦌) := by
      rw [SSet.mem_horn_iff_notMem_range]
      by_cases hj : j = 0
      · refine ⟨Fin.last (n + 2), hlastNe, ?_⟩
        rintro ⟨t, ht⟩
        have hjt : j = Fin.last (n + 2) := by
          simpa [stdSimplex.obj₀Equiv, stdSimplex.const] using ht
        exact h0neLast (hj.symm.trans hjt)
      · refine ⟨0, h0ne, ?_⟩
        rintro ⟨t, ht⟩
        have hjt : j = 0 := by
          simpa [stdSimplex.obj₀Equiv, stdSimplex.const] using ht
        exact hj hjt
    let vi : (Λ[n + 2, i] : SSet.{max u v}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm i, hmemPt i⟩
    let α := sigmaComp C (op ⦋0⦌) (f.app (op ⦋0⦌) vi)
    have hEdgeMem (a b : Fin (n + 3)) (hab : a ≤ b) (j : Fin (n + 3))
        (hji : j ≠ i) (hja : a ≠ j) (hjb : b ≠ j) :
        let e : (Δ[n + 2] : SSet.{max u v}) _⦋1⦌ :=
          stdSimplex.objEquiv.symm (SimplexCategory.mkHom
            ⟨fun t ↦ if t = 0 then a else b, fun t₁ t₂ ht ↦ by
              fin_cases t₁ <;> fin_cases t₂ <;> simp_all⟩)
        e ∈ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{max u v}).Subcomplex).obj (op ⦋1⦌) := by
      rw [SSet.mem_horn_iff_notMem_range]
      refine ⟨j, hji, ?_⟩
      rintro ⟨t, ht⟩
      change (if t = 0 then a else b) = j at ht
      fin_cases t
      · exact hja (by simpa using ht)
      · exact hjb (by simpa using ht)
    have hConst (v : (Λ[n + 2, i] : SSet.{max u v}) _⦋0⦌) :
        sigmaComp C (op ⦋0⦌) (f.app (op ⦋0⦌) v) = α := by
      let k : Fin (n + 3) := stdSimplex.obj₀Equiv v.1
      have hvEq : v = ⟨stdSimplex.obj₀Equiv.symm k, hmemPt k⟩ :=
        Subtype.ext (stdSimplex.obj₀Equiv.symm_apply_apply v.1).symm
      rw [hvEq]
      by_cases hk0 : k = 0
      · rw [hk0]
        let eVal : (Δ[n + 2] : SSet.{max u v}) _⦋1⦌ :=
          stdSimplex.objEquiv.symm (SimplexCategory.mkHom
            ⟨fun t ↦ if t = 0 then (0 : Fin (n + 3)) else i, fun t₁ t₂ ht ↦ by
              fin_cases t₁ <;> fin_cases t₂ <;> simp_all⟩)
        let edge : (Λ[n + 2, i] : SSet.{max u v}).Edge ⟨stdSimplex.obj₀Equiv.symm 0, hmemPt 0⟩ vi :=
          Edge.mk ⟨eVal, hEdgeMem 0 i (Fin.zero_le i) (Fin.last (n + 2)) hlastNe h0neLast hlastNe.symm⟩
            (Subtype.ext (by apply stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl))
            (Subtype.ext (by apply stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl))
        exact sigmaComp_eq_of_map_edge C f edge
      · rcases le_total k i with hki | hik
        · let eVal : (Δ[n + 2] : SSet.{max u v}) _⦋1⦌ :=
            stdSimplex.objEquiv.symm (SimplexCategory.mkHom
              ⟨fun t ↦ if t = 0 then k else i, fun t₁ t₂ ht ↦ by
                fin_cases t₁ <;> fin_cases t₂ <;> simp_all⟩)
          let edge : (Λ[n + 2, i] : SSet.{max u v}).Edge ⟨stdSimplex.obj₀Equiv.symm k, hmemPt k⟩ vi :=
            Edge.mk ⟨eVal, hEdgeMem k i hki 0 h0ne hk0 h0ne.symm⟩
              (Subtype.ext (by apply stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl))
              (Subtype.ext (by apply stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl))
          exact sigmaComp_eq_of_map_edge C f edge
        · let eVal : (Δ[n + 2] : SSet.{max u v}) _⦋1⦌ :=
            stdSimplex.objEquiv.symm (SimplexCategory.mkHom
              ⟨fun t ↦ if t = 0 then i else k, fun t₁ t₂ ht ↦ by
                fin_cases t₁ <;> fin_cases t₂ <;> simp_all⟩)
          let edge : (Λ[n + 2, i] : SSet.{max u v}).Edge vi ⟨stdSimplex.obj₀Equiv.symm k, hmemPt k⟩ :=
            Edge.mk ⟨eVal, hEdgeMem i k hik 0 h0ne h0ne.symm hk0⟩
              (Subtype.ext (by apply stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl))
              (Subtype.ext (by apply stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl))
          exact (sigmaComp_eq_of_map_edge C f edge).symm
    obtain ⟨f₀, hf₀, _⟩ := existsUnique_factor_sigma_ι C f α hConst
    obtain ⟨g₀, hg₀⟩ := SSet.Quasicategory.hornFilling (S := C α) h0 hn f₀
    exact ⟨g₀ ≫ Sigma.ι C α, by rw [← Category.assoc, ← hg₀, hf₀]⟩

end SigmaDecomposition

/-! ### Section 2: Right mapping spaces, full faithfulness, and local smallness of `∐ C` -/

section LocalSmallness

variable {A : Type u} (C : A → SSet.{max u v})

set_option backward.isDefEq.respectTransparency false in
/-- Each summand inclusion `Sigma.ι C α : C α ⟶ ∐ C` induces an isomorphism on right mapping
spaces. -/
theorem isIso_rightMappingSpaceMap_sigma_ι (α : A) (x y : (C α) _⦋0⦌) :
    IsIso (rightMappingSpaceMap (Sigma.ι C α) x y) := by
  let f := rightMappingSpaceMap (Sigma.ι C α) x y
  let x' := (Sigma.ι C α).app (op ⦋0⦌) x
  let y' := (Sigma.ι C α).app (op ⦋0⦌) y
  let a := rightMappingSpaceHomEquiv (rightMappingSpace x' y') x' y' (𝟙 _)
  have hConst (v : (simplicialJoin (rightMappingSpace x' y') (Δ[0] : SSet.{max u v})) _⦋0⦌) :
      sigmaComp C (op ⦋0⦌) (a.val.app (op ⦋0⦌) v) = α := by
    rcases simplicialJoin_vertex_mem_range (rightMappingSpace x' y') (Δ[0] : SSet.{max u v}) v
      with ⟨k, rfl⟩ | ⟨l, rfl⟩
    · change sigmaComp C (op ⦋0⦌) ((simplicialJoinInl _ _ ≫ a.val).app (op ⦋0⦌) k) = α
      rw [a.property.1]
      simp [SSet.const_app, x']
    · change sigmaComp C (op ⦋0⦌) ((simplicialJoinInr _ _ ≫ a.val).app (op ⦋0⦌) l) = α
      rw [a.property.2]
      simp [SSet.const_app, y']
  obtain ⟨a₀, ha₀, _⟩ := existsUnique_factor_sigma_ι C a.val α hConst
  have ha₀l : simplicialJoinInl (rightMappingSpace x' y') (Δ[0] : SSet.{max u v}) ≫ a₀ =
      SSet.const x :=
    (cancel_mono (Sigma.ι C α)).1 (by rw [Category.assoc, ha₀, a.property.1, SSet.const_comp])
  have ha₀r : simplicialJoinInr (rightMappingSpace x' y') (Δ[0] : SSet.{max u v}) ≫ a₀ =
      SSet.const y :=
    (cancel_mono (Sigma.ι C α)).1 (by rw [Category.assoc, ha₀, a.property.2, SSet.const_comp])
  let g : rightMappingSpace x' y' ⟶ rightMappingSpace x y :=
    (rightMappingSpaceHomEquiv _ x y).symm ⟨a₀, ha₀l, ha₀r⟩
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply (rightMappingSpaceHomEquiv _ x y).injective
    apply Subtype.ext
    apply (cancel_mono (Sigma.ι C α)).1
    rw [rightMappingSpaceHomEquiv_naturality, Category.assoc]
    have hgVal : (rightMappingSpaceHomEquiv _ x y g).val = a₀ := by
      dsimp only [g]; rw [Equiv.apply_symm_apply]
    rw [hgVal, ha₀]
    have hNat := rightMappingSpaceHomEquiv_naturality x' y' f (𝟙 _)
    rw [Category.comp_id] at hNat
    rw [← hNat]
    simpa only [f, Category.id_comp] using rightMappingSpaceMap_homEquiv (Sigma.ι C α) x y (𝟙 _)
  · apply (rightMappingSpaceHomEquiv _ x' y').injective
    apply Subtype.ext
    rw [rightMappingSpaceMap_homEquiv]
    have hgVal : (rightMappingSpaceHomEquiv _ x y g).val = a₀ := by
      dsimp only [g]; rw [Equiv.apply_symm_apply]
    rw [hgVal, ha₀]

/-- Each summand inclusion `Sigma.ι C α : C α ⟶ ∐ C` is fully faithful. -/
theorem isFullyFaithful_sigma_ι [∀ α : A, (C α).Quasicategory] (α : A) :
    SimplicialMap.IsFullyFaithful (Sigma.ι C α) := by
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap]
  intro x y
  let : IsIso (rightMappingSpaceMap (Sigma.ι C α) x y) := isIso_rightMappingSpaceMap_sigma_ι C α x y
  exact hasSimplicialHomotopyInverse_of_isIso _

/-- Cross-summand right mapping spaces in `∐ C` are empty in every degree. -/
theorem isEmpty_rightMappingSpace_sigma_ι_of_ne {α β : A} (hαβ : α ≠ β)
    (x : (C α) _⦋0⦌) (y : (C β) _⦋0⦌) (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((rightMappingSpace ((Sigma.ι C α).app (op ⦋0⦌) x)
      ((Sigma.ι C β).app (op ⦋0⦌) y)).obj d) := by
  rcases d with ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    refine ⟨fun s ↦ ?_⟩
    let a := rightMappingSpaceHomEquiv (Δ[n] : SSet.{max u v})
      ((Sigma.ι C α).app (op ⦋0⦌) x) ((Sigma.ι C β).app (op ⦋0⦌) y) (SSet.yonedaEquiv.symm s)
    have hEq := sigmaComp_join_const C a.val
      (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 0)
      ((simplicialJoinInl (Δ[n] : SSet.{max u v}) (Δ[0] : SSet.{max u v})).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))
    have hL : a.val.app (op ⦋0⦌) ((simplicialJoinInl _ _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
        (Sigma.ι C α).app (op ⦋0⦌) x := by
      change (simplicialJoinInl _ _ ≫ a.val).app (op ⦋0⦌) _ = _
      rw [a.property.1]
      simp [SSet.const_app]
    have hR : a.val.app (op ⦋0⦌) ((simplicialJoinInr _ _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
        (Sigma.ι C β).app (op ⦋0⦌) y := by
      change (simplicialJoinInr _ _ ≫ a.val).app (op ⦋0⦌) _ = _
      rw [a.property.2]
      simp [SSet.const_app]
    rw [hL, hR, sigmaComp_ι, sigmaComp_ι] at hEq
    exact hαβ hEq

/-- Every degreewise empty Kan complex is essentially `u`-small. -/
theorem isEssentiallySmallSpace_of_isEmpty {X : SSet.{max u v}} [X.KanComplex]
    (hE : ∀ d : SimplexCategoryᵒᵖ, IsEmpty (X.obj d)) :
    IsEssentiallySmallSpace.{u, max u v} X := by
  refine ⟨X, fun d ↦ ?_, inferInstance, 𝟙 X, simplicialGeometricWeakEquivalences.id_mem X⟩
  let := hE d
  infer_instance

/-- Local `u`-smallness of a small coproduct `∐ C` is equivalent to local `u`-smallness of each
summand `C α`. -/
theorem isLocallySmallQuasicategory_sigmaObj_iff [∀ α : A, (C α).Quasicategory] :
    IsLocallySmallQuasicategory.{u, max u v} (∐ C) ↔
      ∀ α : A, IsLocallySmallQuasicategory.{u, max u v} (C α) := by
  constructor
  · intro h α x y
    let : IsIso (rightMappingSpaceMap (Sigma.ι C α) x y) :=
      isIso_rightMappingSpaceMap_sigma_ι C α x y
    exact essentiallySmallSpace_iso (asIso (rightMappingSpaceMap (Sigma.ι C α) x y)).symm
      (h ((Sigma.ι C α).app (op ⦋0⦌) x) ((Sigma.ι C α).app (op ⦋0⦌) y))
  · intro h x y
    obtain ⟨⟨α, x₀⟩, rfl⟩ := (sigmaObjEquiv C (op ⦋0⦌)).symm.surjective x
    obtain ⟨⟨β, y₀⟩, rfl⟩ := (sigmaObjEquiv C (op ⦋0⦌)).symm.surjective y
    rw [sigmaObjEquiv_symm_mk, sigmaObjEquiv_symm_mk]
    by_cases hαβ : α = β
    · subst hαβ
      let : IsIso (rightMappingSpaceMap (Sigma.ι C α) x₀ y₀) :=
        isIso_rightMappingSpaceMap_sigma_ι C α x₀ y₀
      exact essentiallySmallSpace_iso (asIso (rightMappingSpaceMap (Sigma.ι C α) x₀ y₀))
        (h α x₀ y₀)
    · let : (rightMappingSpace ((Sigma.ι C α).app (op ⦋0⦌) x₀)
          ((Sigma.ι C β).app (op ⦋0⦌) y₀)).KanComplex :=
        rightMappingSpace_kanComplex _ _
      exact isEssentiallySmallSpace_of_isEmpty (isEmpty_rightMappingSpace_sigma_ι_of_ne C hαβ x₀ y₀)

private theorem rightMappingSpaceMap_comp_book {X Y Z : SSet.{w}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x y : X _⦋0⦌) :
    rightMappingSpaceMap (f ≫ g) x y =
      rightMappingSpaceMap f x y ≫
        rightMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) := by
  apply (rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  have hL : (rightMappingSpaceHomEquiv _ _ _ (rightMappingSpaceMap (f ≫ g) x y)).val =
      (rightMappingSpaceHomEquiv _ x y (𝟙 _)).val ≫ (f ≫ g) := by
    rw [← Category.id_comp (rightMappingSpaceMap (f ≫ g) x y), rightMappingSpaceMap_homEquiv]
  have hR : (rightMappingSpaceHomEquiv _ _ _
      (rightMappingSpaceMap f x y ≫
        rightMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))).val =
      ((rightMappingSpaceHomEquiv _ x y (𝟙 _)).val ≫ f) ≫ g := by
    rw [rightMappingSpaceMap_homEquiv, ← Category.id_comp (rightMappingSpaceMap f x y),
      rightMappingSpaceMap_homEquiv]
  exact hL.trans ((Category.assoc _ _ _).symm.trans hR.symm)

private theorem rightMappingSpaceMap_congr {X Y : SSet.{w}} {f g : X ⟶ Y} (h : f = g)
    (x y : X _⦋0⦌) :
    rightMappingSpaceMap f x y =
      rightMappingSpaceMap g x y ≫ eqToHom (by rw [h]) := by
  subst h; simp

/-- A coproduct of fully faithful functors between quasicategories is fully faithful. -/
theorem isFullyFaithful_sigmaMap {B : A → SSet.{max u v}}
    [∀ α : A, (B α).Quasicategory] [∀ α : A, (C α).Quasicategory]
    (f : ∀ α : A, B α ⟶ C α) (hf : ∀ α : A, SimplicialMap.IsFullyFaithful (f α)) :
    SimplicialMap.IsFullyFaithful (Limits.Sigma.map f) := by
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap]
  intro x y
  obtain ⟨⟨α, x₀⟩, rfl⟩ := (sigmaObjEquiv B (op ⦋0⦌)).symm.surjective x
  obtain ⟨⟨β, y₀⟩, rfl⟩ := (sigmaObjEquiv B (op ⦋0⦌)).symm.surjective y
  rw [sigmaObjEquiv_symm_mk, sigmaObjEquiv_symm_mk]
  by_cases hαβ : α = β
  · subst hαβ
    have hι : Sigma.ι B α ≫ Limits.Sigma.map f = f α ≫ Sigma.ι C α := Limits.Sigma.ι_map f α
    have hxEq : (Sigma.ι C α).app (op ⦋0⦌) ((f α).app (op ⦋0⦌) x₀) =
        (Limits.Sigma.map f).app (op ⦋0⦌) ((Sigma.ι B α).app (op ⦋0⦌) x₀) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hι (op ⦋0⦌)) x₀).symm
    have hyEq : (Sigma.ι C α).app (op ⦋0⦌) ((f α).app (op ⦋0⦌) y₀) =
        (Limits.Sigma.map f).app (op ⦋0⦌) ((Sigma.ι B α).app (op ⦋0⦌) y₀) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hι (op ⦋0⦌)) y₀).symm
    have hComp : rightMappingSpaceMap (Sigma.ι B α) x₀ y₀ ≫
          rightMappingSpaceMap (Limits.Sigma.map f)
            ((Sigma.ι B α).app (op ⦋0⦌) x₀) ((Sigma.ι B α).app (op ⦋0⦌) y₀) =
        rightMappingSpaceMap (f α) x₀ y₀ ≫
          rightMappingSpaceMap (Sigma.ι C α)
            ((f α).app (op ⦋0⦌) x₀) ((f α).app (op ⦋0⦌) y₀) ≫
          eqToHom (by rw [hxEq, hyEq]) := by
      rw [← rightMappingSpaceMap_comp_book (Sigma.ι B α) (Limits.Sigma.map f) x₀ y₀,
        ← Category.assoc, ← rightMappingSpaceMap_comp_book (f α) (Sigma.ι C α) x₀ y₀]
      exact rightMappingSpaceMap_congr hι x₀ y₀
    let : IsIso (rightMappingSpaceMap (Sigma.ι B α) x₀ y₀) :=
      isIso_rightMappingSpaceMap_sigma_ι B α x₀ y₀
    let : IsIso (rightMappingSpaceMap (Sigma.ι C α) ((f α).app (op ⦋0⦌) x₀) ((f α).app (op ⦋0⦌) y₀)) :=
      isIso_rightMappingSpaceMap_sigma_ι C α _ _
    let : (rightMappingSpace x₀ y₀).KanComplex := rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace ((Sigma.ι B α).app (op ⦋0⦌) x₀) ((Sigma.ι B α).app (op ⦋0⦌) y₀)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace ((f α).app (op ⦋0⦌) x₀) ((f α).app (op ⦋0⦌) y₀)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace ((Sigma.ι C α).app (op ⦋0⦌) ((f α).app (op ⦋0⦌) x₀))
        ((Sigma.ι C α).app (op ⦋0⦌) ((f α).app (op ⦋0⦌) y₀))).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace ((Limits.Sigma.map f).app (op ⦋0⦌) ((Sigma.ι B α).app (op ⦋0⦌) x₀))
        ((Limits.Sigma.map f).app (op ⦋0⦌) ((Sigma.ι B α).app (op ⦋0⦌) y₀))).KanComplex :=
      rightMappingSpace_kanComplex _ _
    have hMapEq : rightMappingSpaceMap (Limits.Sigma.map f)
        ((Sigma.ι B α).app (op ⦋0⦌) x₀) ((Sigma.ι B α).app (op ⦋0⦌) y₀) =
        inv (rightMappingSpaceMap (Sigma.ι B α) x₀ y₀) ≫
          rightMappingSpaceMap (f α) x₀ y₀ ≫
          rightMappingSpaceMap (Sigma.ι C α)
            ((f α).app (op ⦋0⦌) x₀) ((f α).app (op ⦋0⦌) y₀) ≫
          eqToHom (by rw [hxEq, hyEq]) := by
      rw [IsIso.eq_inv_comp]
      exact hComp
    rw [hMapEq]
    have hfα := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap
      (f α)).1 (hf α) x₀ y₀
    exact (geometricEquivalence_iff_homotopyInverse _).1
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso _)
        (simplicialGeometricWeakEquivalences.comp_mem _ _
          (simplicialGeometricWeakEquivalences_of_homotopyInverse hfα)
          (simplicialGeometricWeakEquivalences.comp_mem _ _
            (simplicialGeometricWeakEquivalences.of_isIso _)
            (simplicialGeometricWeakEquivalences.of_isIso _))))
  · have hE₁ := isEmpty_rightMappingSpace_sigma_ι_of_ne B hαβ x₀ y₀
    have hE₂ : ∀ d, IsEmpty ((rightMappingSpace
        ((Limits.Sigma.map f).app (op ⦋0⦌) ((Sigma.ι B α).app (op ⦋0⦌) x₀))
        ((Limits.Sigma.map f).app (op ⦋0⦌) ((Sigma.ι B β).app (op ⦋0⦌) y₀))).obj d) := by
      have hx : (Limits.Sigma.map f).app (op ⦋0⦌) ((Sigma.ι B α).app (op ⦋0⦌) x₀) =
          (Sigma.ι C α).app (op ⦋0⦌) ((f α).app (op ⦋0⦌) x₀) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.Sigma.ι_map f α) (op ⦋0⦌)) x₀
      have hy : (Limits.Sigma.map f).app (op ⦋0⦌) ((Sigma.ι B β).app (op ⦋0⦌) y₀) =
          (Sigma.ι C β).app (op ⦋0⦌) ((f β).app (op ⦋0⦌) y₀) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.Sigma.ι_map f β) (op ⦋0⦌)) y₀
      rw [hx, hy]
      exact isEmpty_rightMappingSpace_sigma_ι_of_ne C hαβ _ _
    have hIso : IsIso (rightMappingSpaceMap (Limits.Sigma.map f)
        ((Sigma.ι B α).app (op ⦋0⦌) x₀) ((Sigma.ι B β).app (op ⦋0⦌) y₀)) := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      rw [isIso_iff_bijective]
      exact ⟨fun a ↦ (hE₁ d).elim a, fun b ↦ (hE₂ d).elim b⟩
    exact hasSimplicialHomotopyInverse_of_isIso _

end LocalSmallness

/-! ### Section 3: Undercategories, colimits, filtered colimits, and compactness in `∐ C` -/

section FilteredColimitsAndCompactness

variable {A : Type u} (C : A → SSet.{max u v})

set_option backward.isDefEq.respectTransparency false in
/-- For any non-empty shape `K`, postcomposing a diagram `p : K ⟶ C α` with the summand inclusion
`Sigma.ι C α` induces an isomorphism of undercategories. -/
theorem isIso_simplicialUndercategoryChange_sigma_ι {K : SSet.{max u v}}
    (hK : Nonempty (K _⦋0⦌)) (α : A) (p : K ⟶ C α) :
    IsIso (simplicialUndercategoryChange (r := p ≫ Sigma.ι C α) p (𝟙 K) (Sigma.ι C α)
      (Category.id_comp _)) := by
  obtain ⟨k₀⟩ := hK
  let φ := simplicialUndercategoryChange (r := p ≫ Sigma.ι C α) p (𝟙 K) (Sigma.ι C α)
    (Category.id_comp _)
  let U := simplicialUndercategory (p ≫ Sigma.ι C α)
  let z := simplicialUndercategoryHomEquiv (p ≫ Sigma.ι C α) U (𝟙 U)
  have hConst (v : (simplicialJoin K U) _⦋0⦌) :
      sigmaComp C (op ⦋0⦌) (z.val.app (op ⦋0⦌) v) = α := by
    rcases simplicialJoin_vertex_mem_range K U v with ⟨k, rfl⟩ | ⟨u, rfl⟩
    · change sigmaComp C (op ⦋0⦌) ((simplicialJoinInl K U ≫ z.val).app (op ⦋0⦌) k) = α
      rw [z.property]
      exact sigmaComp_ι C (op ⦋0⦌) α (p.app (op ⦋0⦌) k)
    · have h1 := sigmaComp_join_const C z.val k₀ u ((simplicialJoinInl K U).app (op ⦋0⦌) k₀)
      have hL : sigmaComp C (op ⦋0⦌) (z.val.app (op ⦋0⦌) ((simplicialJoinInl K U).app (op ⦋0⦌) k₀)) = α := by
        change sigmaComp C (op ⦋0⦌) ((simplicialJoinInl K U ≫ z.val).app (op ⦋0⦌) k₀) = α
        rw [z.property]
        exact sigmaComp_ι C (op ⦋0⦌) α (p.app (op ⦋0⦌) k₀)
      exact h1.symm.trans hL
  obtain ⟨z₀, hz₀, _⟩ := existsUnique_factor_sigma_ι C z.val α hConst
  have hz₀Base : simplicialJoinInl K U ≫ z₀ = p :=
    (cancel_mono (Sigma.ι C α)).1 (by rw [Category.assoc, hz₀, z.property])
  let ψ : U ⟶ simplicialUndercategory p :=
    (simplicialUndercategoryHomEquiv p U).symm ⟨z₀, hz₀Base⟩
  refine ⟨⟨ψ, ?_, ?_⟩⟩
  · apply (simplicialUndercategoryHomEquiv p _).injective
    apply Subtype.ext
    apply (cancel_mono (Sigma.ι C α)).1
    rw [simplicialUndercategoryHomEquiv_naturality, Category.assoc]
    have hψVal : (simplicialUndercategoryHomEquiv p U ψ).val = z₀ := by
      dsimp only [ψ]; rw [Equiv.apply_symm_apply]
    rw [hψVal, hz₀]
    have hNat := simplicialUndercategoryHomEquiv_naturality (p ≫ Sigma.ι C α) φ (𝟙 U)
    rw [Category.comp_id] at hNat
    rw [← hNat]
    have hφ := simplicialUndercategoryHomEquiv_change p (𝟙 K) (Sigma.ι C α) (Category.id_comp _) (𝟙 _)
    rw [Category.id_comp] at hφ
    rw [hφ]
    have hId : simplicialJoinBifunctor.map (𝟙 K ×ₘ 𝟙 (simplicialUndercategory p)) = 𝟙 _ :=
      simplicialJoinBifunctor.map_id (K, simplicialUndercategory p)
    rw [hId, Category.id_comp]
  · apply (simplicialUndercategoryHomEquiv (p ≫ Sigma.ι C α) U).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change]
    have hId : simplicialJoinBifunctor.map (𝟙 K ×ₘ 𝟙 U) = 𝟙 _ :=
      simplicialJoinBifunctor.map_id (K, U)
    have hψVal : (simplicialUndercategoryHomEquiv p U ψ).val = z₀ := by
      dsimp only [ψ]; rw [Equiv.apply_symm_apply]
    rw [hId, Category.id_comp, hψVal, hz₀]

set_option backward.isDefEq.respectTransparency false in
/-- For any non-empty shape `K`, a cocone `c : K▷ ⟶ C α` is a colimit diagram in `C α` if and only
if `c ≫ Sigma.ι C α` is a colimit diagram in `∐ C`. -/
theorem isColimitDiagram_comp_sigma_ι_iff {K : SSet.{max u v}}
    (hK : Nonempty (K _⦋0⦌)) (α : A) (c : simplicialRightCone K ⟶ C α) :
    IsColimitDiagram (c ≫ Sigma.ι C α) ↔ IsColimitDiagram c := by
  let p : K ⟶ C α := simplicialRightConeDiagram.app K ≫ c
  let φ := simplicialUndercategoryChange (r := p ≫ Sigma.ι C α) p (𝟙 K) (Sigma.ι C α)
    (Category.id_comp _)
  let : IsIso φ := isIso_simplicialUndercategoryChange_sigma_ι C hK α p
  let x := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have hxVal : (simplicialUndercategoryVertexEquiv p x).val = c := by
    dsimp only [x]; rw [Equiv.apply_symm_apply]
  have hφxVal : (simplicialUndercategoryVertexEquiv (p ≫ Sigma.ι C α) (φ.app (op ⦋0⦌) x)).val =
      c ≫ Sigma.ι C α := by
    rw [simplicialUndercategoryVertexEquiv_apply_val]
    have hy : SSet.yonedaEquiv.symm (φ.app (op ⦋0⦌) x) = SSet.yonedaEquiv.symm x ≫ φ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hy, simplicialUndercategoryHomEquiv_change]
    have hId : simplicialJoinBifunctor.map (𝟙 K ×ₘ 𝟙 (Δ[0] : SSet.{max u v})) = 𝟙 _ :=
      simplicialJoinBifunctor.map_id (K, (Δ[0] : SSet.{max u v}))
    rw [hId, Category.id_comp, ← simplicialUndercategoryVertexEquiv_apply_val, hxVal]
  have hLeft : IsColimitDiagram (c ≫ Sigma.ι C α) ↔
      IsInitial (simplicialUndercategory (p ≫ Sigma.ι C α)) (φ.app (op ⦋0⦌) x) := by
    have := isInfinityColimit_iff_isColimitDiagram (p ≫ Sigma.ι C α) (φ.app (op ⦋0⦌) x)
    rw [hφxVal] at this
    exact this.symm
  have hRight : IsColimitDiagram c ↔ IsInitial (simplicialUndercategory p) x := by
    have := isInfinityColimit_iff_isColimitDiagram p x
    rw [hxVal] at this
    exact this.symm
  rw [hLeft, hRight]
  let e := asIso φ
  constructor
  · intro hInit
    rw [isInitial_iff_boundary] at hInit ⊢
    intro n g hg
    obtain ⟨l, hl⟩ := hInit n (g ≫ e.hom) (by
      change e.hom.app (op ⦋0⦌) (g.app (op ⦋0⦌) (boundaryFirstVertex n)) = e.hom.app (op ⦋0⦌) x
      rw [hg])
    exact ⟨l ≫ e.inv, by rw [← Category.assoc, hl, Category.assoc, e.hom_inv_id, Category.comp_id]⟩
  · intro hInit
    rw [isInitial_iff_boundary] at hInit ⊢
    intro n g hg
    obtain ⟨l, hl⟩ := hInit n (g ≫ e.inv) (by
      change e.inv.app (op ⦋0⦌) (g.app (op ⦋0⦌) (boundaryFirstVertex n)) = x
      rw [hg]
      have hInv := ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x
      exact hInv)
    exact ⟨l ≫ e.hom, by rw [← Category.assoc, hl]; simp⟩

private theorem simplicialUndercategoryChange_eqToHom {K X S : SSet.{w}} {p : K ⟶ X}
    {r₁ r₂ : K ⟶ S} (q : X ⟶ S) (h₁ : 𝟙 K ≫ p ≫ q = r₁) (h₂ : r₁ = r₂) :
    simplicialUndercategoryChange (r := r₂) p (𝟙 K) q (h₁.trans h₂) =
      simplicialUndercategoryChange (r := r₁) p (𝟙 K) q h₁ ≫
        eqToHom (congrArg simplicialUndercategory h₂) := by
  subst h₂; simp

set_option backward.isDefEq.respectTransparency false in
/-- A small coproduct `∐ C` admits `u`-small `κ`-filtered colimits if and only if `κ` is regular
and each summand `C α` admits `u`-small `κ`-filtered colimits. -/
theorem hasSmallKappaFilteredColimits_sigmaObj_iff [∀ α : A, (C α).Quasicategory]
    (κ : Cardinal.{w}) :
    HasSmallKappaFilteredColimits.{max u v, w, u} (∐ C) κ ↔
      κ.IsRegular ∧ ∀ α : A, HasSmallKappaFilteredColimits.{max u v, w, u} (C α) κ := by
  constructor
  · intro h
    refine ⟨h.isRegular, fun α ↦ ⟨inferInstance, h.isRegular, fun {K} _ hK p ↦ ?_⟩⟩
    obtain ⟨c, hcBase, hcCol⟩ := h.exists_colimit hK (p ≫ Sigma.ι C α)
    obtain ⟨k₀⟩ := hK.nonempty_vertices
    let β := sigmaComp C (op ⦋0⦌) (c.app (op ⦋0⦌) (simplicialRightConeVertex K))
    obtain ⟨c₀, hc₀, _⟩ := existsUnique_factor_sigma_ι_rightCone C c
    have hβα : β = α := by
      have h1 := sigmaComp_rightCone_inl C c k₀
      have hL : sigmaComp C (op ⦋0⦌) ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k₀) = α := by
        rw [hcBase]
        exact sigmaComp_ι C (op ⦋0⦌) α (p.app (op ⦋0⦌) k₀)
      exact h1.symm.trans hL
    let cα : simplicialRightCone K ⟶ C α := c₀ ≫ eqToHom (congrArg C hβα)
    have hcα : cα ≫ Sigma.ι C α = c := by
      dsimp only [cα]
      rw [Category.assoc, eqToHom_sigma_ι C hβα, hc₀]
    refine ⟨cα, (cancel_mono (Sigma.ι C α)).1 (by rw [Category.assoc, hcα, hcBase]), ?_⟩
    exact (isColimitDiagram_comp_sigma_ι_iff C ⟨k₀⟩ α cα).1 (hcα.symm ▸ hcCol)
  · rintro ⟨hκ, h⟩
    refine ⟨inferInstance, hκ, fun {K} _ hK p ↦ ?_⟩
    obtain ⟨α, p₀, hp₀⟩ := exists_factor_sigma_ι_of_isKappaFiltered C hK p
    obtain ⟨c₀, hc₀Base, hc₀Col⟩ := (h α).exists_colimit hK p₀
    refine ⟨c₀ ≫ Sigma.ι C α, by rw [← Category.assoc, hc₀Base, hp₀], ?_⟩
    exact (isColimitDiagram_comp_sigma_ι_iff C hK.nonempty_vertices α c₀).2 hc₀Col

set_option backward.isDefEq.respectTransparency false in
/-- Under `HasSmallKappaFilteredColimits (∐ C) κ`, an object `(Sigma.ι C α)(x)` is `κ`-compact in
`∐ C` if and only if `x` is `κ`-compact in `C α`. -/
theorem isKappaCompactObject_sigma_ι_iff [∀ α : A, (C α).Quasicategory] {κ : Cardinal.{w}}
    (hCol : HasSmallKappaFilteredColimits.{max u v, w, u} (∐ C) κ)
    (α : A) (x : (C α) _⦋0⦌) :
    IsKappaCompactObject.{max u v, w, u} κ ((Sigma.ι C α).app (op ⦋0⦌) x) ↔
      IsKappaCompactObject.{max u v, w, u} κ x := by
  have hColα : HasSmallKappaFilteredColimits.{max u v, w, u} (C α) κ :=
    ((hasSmallKappaFilteredColimits_sigmaObj_iff C κ).1 hCol).2 α
  let y := (Sigma.ι C α).app (op ⦋0⦌) x
  have hConeEquiv {K : SSet.{max u v}} (c₀ : simplicialRightCone K ⟶ C α) :
      IsColimitDiagram (compactTestCone y (c₀ ≫ Sigma.ι C α)) ↔
        IsColimitDiagram (compactTestCone x c₀) := by
    rw [isColimitDiagram_compactTestCone_iff, isColimitDiagram_compactTestCone_iff]
    let πx := simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{max u v}) ⟶ C α)
    let πy := simplicialUndercategoryProjection (SSet.const y : (Δ[0] : SSet.{max u v}) ⟶ ∐ C)
    let φ := simplicialUndercategoryChange (r := SSet.const y) (SSet.const x) (𝟙 Δ[0]) (Sigma.ι C α)
      (by rw [Category.id_comp, SSet.const_comp])
    let : IsIso φ := by
      have hConstEq : (SSet.const x : (Δ[0] : SSet.{max u v}) ⟶ C α) ≫ Sigma.ι C α = SSet.const y :=
        SSet.const_comp x (Sigma.ι C α)
      have hIso0 := isIso_simplicialUndercategoryChange_sigma_ι C
        ⟨stdSimplex.obj₀Equiv.symm 0⟩ α (SSet.const x : (Δ[0] : SSet.{max u v}) ⟶ C α)
      have hφEq : φ = simplicialUndercategoryChange (r := SSet.const x ≫ Sigma.ι C α)
          (SSet.const x) (𝟙 Δ[0]) (Sigma.ι C α) (Category.id_comp _) ≫
          eqToHom (congrArg simplicialUndercategory hConstEq) :=
        simplicialUndercategoryChange_eqToHom (Sigma.ι C α) (Category.id_comp _) hConstEq
      rw [hφEq]
      infer_instance
    have hφProj : φ ≫ πy = πx ≫ Sigma.ι C α :=
      simplicialUndercategoryChange_projection (SSet.const x) (𝟙 Δ[0]) (Sigma.ι C α) _
    let p₁ : pullback πx c₀ ⟶ pullback πy (c₀ ≫ Sigma.ι C α) :=
      pullback.lift (pullback.fst πx c₀ ≫ φ) (pullback.snd πx c₀) (by
        rw [Category.assoc, hφProj, ← Category.assoc, pullback.condition, Category.assoc])
    let p₂ : pullback πy (c₀ ≫ Sigma.ι C α) ⟶ pullback πx c₀ :=
      pullback.lift (pullback.fst πy (c₀ ≫ Sigma.ι C α) ≫ inv φ)
        (pullback.snd πy (c₀ ≫ Sigma.ι C α)) (by
          apply (cancel_mono (Sigma.ι C α)).1
          rw [Category.assoc, ← hφProj, Category.assoc, IsIso.inv_hom_id_assoc, pullback.condition,
            Category.assoc])
    have hp₁₂ : p₁ ≫ p₂ = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [p₁, p₂]
    have hp₂₁ : p₂ ≫ p₁ = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [p₁, p₂]
    let eP : pullback πx c₀ ≅ pullback πy (c₀ ≫ Sigma.ι C α) := Iso.mk p₁ p₂ hp₁₂ hp₂₁
    have heP_snd : eP.hom ≫ pullback.snd πy (c₀ ≫ Sigma.ι C α) = pullback.snd πx c₀ :=
      pullback.lift_snd ..
    let jK := simplicialRightConeDiagram.app K
    let q₁ : pullback (pullback.snd πx c₀) jK ⟶ pullback (pullback.snd πy (c₀ ≫ Sigma.ι C α)) jK :=
      pullback.lift (pullback.fst _ _ ≫ eP.hom) (pullback.snd _ _) (by
        rw [Category.assoc, heP_snd, pullback.condition])
    let q₂ : pullback (pullback.snd πy (c₀ ≫ Sigma.ι C α)) jK ⟶ pullback (pullback.snd πx c₀) jK :=
      pullback.lift (pullback.fst _ _ ≫ eP.inv) (pullback.snd _ _) (by
        rw [Category.assoc, ← heP_snd, eP.inv_hom_id_assoc, pullback.condition])
    have hq₁₂ : q₁ ≫ q₂ = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [q₁, q₂]
    have hq₂₁ : q₂ ≫ q₁ = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [q₁, q₂]
    let eQ : pullback (pullback.snd πx c₀) jK ≅ pullback (pullback.snd πy (c₀ ≫ Sigma.ι C α)) jK :=
      Iso.mk q₁ q₂ hq₁₂ hq₂₁
    have hSq : eQ.hom ≫ pullback.fst (pullback.snd πy (c₀ ≫ Sigma.ι C α)) jK =
        pullback.fst (pullback.snd πx c₀) jK ≫ eP.hom :=
      pullback.lift_fst ..
    have : IsIso eP.hom := Iso.isIso_hom eP
    have : IsIso eP.inv := Iso.isIso_inv eP
    have : IsIso eQ.hom := Iso.isIso_hom eQ
    have : IsIso eQ.inv := Iso.isIso_inv eQ
    constructor
    · intro hW
      have hEq : pullback.fst (pullback.snd πx c₀) jK =
          eQ.hom ≫ pullback.fst (pullback.snd πy (c₀ ≫ Sigma.ι C α)) jK ≫ eP.inv := by
        rw [← Category.assoc, hSq, Category.assoc, eP.hom_inv_id, Category.comp_id]
      rw [hEq]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso eQ.hom)
        (simplicialGeometricWeakEquivalences.comp_mem _ _ hW
          (simplicialGeometricWeakEquivalences.of_isIso eP.inv))
    · intro hW
      have hEq : pullback.fst (pullback.snd πy (c₀ ≫ Sigma.ι C α)) jK =
          eQ.inv ≫ pullback.fst (pullback.snd πx c₀) jK ≫ eP.hom := by
        rw [← hSq, eQ.inv_hom_id_assoc]
      rw [hEq]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso eQ.inv)
        (simplicialGeometricWeakEquivalences.comp_mem _ _ hW
          (simplicialGeometricWeakEquivalences.of_isIso eP.hom))
  constructor
  · intro hy
    refine ⟨hColα, fun {K} _ hK c₀ hc₀ ↦ ?_⟩
    exact (hConeEquiv c₀).1 (hy.2 hK (c₀ ≫ Sigma.ι C α)
      ((isColimitDiagram_comp_sigma_ι_iff C hK.nonempty_vertices α c₀).2 hc₀))
  · intro hx
    refine ⟨hCol, fun {K} _ hK c hc ↦ ?_⟩
    let β := sigmaComp C (op ⦋0⦌) (c.app (op ⦋0⦌) (simplicialRightConeVertex K))
    obtain ⟨c₀, hc₀, _⟩ := existsUnique_factor_sigma_ι_rightCone C c
    by_cases hβα : β = α
    · let cα : simplicialRightCone K ⟶ C α := c₀ ≫ eqToHom (congrArg C hβα)
      have hcα : cα ≫ Sigma.ι C α = c := by
        dsimp only [cα]
        rw [Category.assoc, eqToHom_sigma_ι C hβα, hc₀]
      rw [← hcα]
      exact (hConeEquiv cα).2
        (hx.2 hK cα ((isColimitDiagram_comp_sigma_ι_iff C hK.nonempty_vertices α cα).1
          (hcα.symm ▸ hc)))
    · rw [isColimitDiagram_compactTestCone_iff]
      let πy := simplicialUndercategoryProjection (SSet.const y : (Δ[0] : SSet.{max u v}) ⟶ ∐ C)
      have hEmptyP (d : SimplexCategoryᵒᵖ) : IsEmpty ((pullback πy c).obj d) := by
        rcases d with ⟨d⟩
        induction d using SimplexCategory.rec with
        | _ n =>
          refine ⟨fun z ↦ ?_⟩
          let u := (pullback.fst πy c).app (op ⦋n⦌) z
          let v := (pullback.snd πy c).app (op ⦋n⦌) z
          have hCond : πy.app (op ⦋n⦌) u = c.app (op ⦋n⦌) v :=
            ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := πy) (g := c)) (op ⦋n⦌)) z
          have hCompR : sigmaComp C (op ⦋n⦌) (c.app (op ⦋n⦌) v) = β := by
            rw [← hc₀]
            exact sigmaComp_ι C (op ⦋n⦌) β (c₀.app (op ⦋n⦌) v)
          have hCompL : sigmaComp C (op ⦋n⦌) (πy.app (op ⦋n⦌) u) = α := by
            let a := simplicialUndercategoryHomEquiv (SSet.const y : (Δ[0] : SSet.{max u v}) ⟶ ∐ C)
              (Δ[n] : SSet.{max u v}) (SSet.yonedaEquiv.symm u)
            have hProj : SSet.yonedaEquiv.symm (πy.app (op ⦋n⦌) u) =
                simplicialJoinInr (Δ[0] : SSet.{max u v}) (Δ[n] : SSet.{max u v}) ≫ a.val := by
              have h1 : SSet.yonedaEquiv.symm (πy.app (op ⦋n⦌) u) = SSet.yonedaEquiv.symm u ≫ πy := by
                apply SSet.yonedaEquiv.injective
                rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
              rw [h1, simplicialUndercategoryProjection_homEquiv]
            let pt0 : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const ⦋0⦌ ⦋n⦌ 0
            have hv0 : (∐ C).map pt0.op (πy.app (op ⦋n⦌) u) =
                (simplicialJoinInr (Δ[0] : SSet.{max u v}) Δ[n] ≫ a.val).app (op ⦋0⦌)
                  (stdSimplex.obj₀Equiv.symm 0) := by
              have hApp := congrArg (fun m : (Δ[n] : SSet.{max u v}) ⟶ ∐ C ↦
                m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hProj
              refine (?_ : (∐ C).map pt0.op (πy.app (op ⦋n⦌) u) =
                (SSet.yonedaEquiv.symm (πy.app (op ⦋n⦌) u)).app (op ⦋0⦌)
                  (stdSimplex.obj₀Equiv.symm 0)).trans hApp
              rfl
            have hEq := sigmaComp_join_const C a.val
              (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 0)
              ((simplicialJoinInl (Δ[0] : SSet.{max u v}) Δ[n]).app (op ⦋0⦌)
                (stdSimplex.obj₀Equiv.symm 0))
            have hL0 : a.val.app (op ⦋0⦌) ((simplicialJoinInl _ _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = y := by
              change (simplicialJoinInl _ _ ≫ a.val).app (op ⦋0⦌) _ = _
              rw [a.property]
              simp [SSet.const_app]
            calc
              sigmaComp C (op ⦋n⦌) (πy.app (op ⦋n⦌) u)
                  = sigmaComp C (op ⦋0⦌) ((∐ C).map pt0.op (πy.app (op ⦋n⦌) u)) :=
                      (sigmaComp_map C pt0.op _).symm
              _ = sigmaComp C (op ⦋0⦌) (a.val.app (op ⦋0⦌)
                    ((simplicialJoinInr (Δ[0] : SSet.{max u v}) Δ[n]).app (op ⦋0⦌)
                      (stdSimplex.obj₀Equiv.symm 0))) := by rw [hv0]; rfl
              _ = sigmaComp C (op ⦋0⦌) (a.val.app (op ⦋0⦌)
                    ((simplicialJoinInl (Δ[0] : SSet.{max u v}) Δ[n]).app (op ⦋0⦌)
                      (stdSimplex.obj₀Equiv.symm 0))) := hEq.symm
              _ = α := by rw [hL0]; exact sigmaComp_ι C (op ⦋0⦌) α x
          exact hβα (hCompR.symm.trans (hCond ▸ hCompL))
      have hIso : IsIso (pullback.fst (pullback.snd πy c) (simplicialRightConeDiagram.app K)) := by
        rw [NatTrans.isIso_iff_isIso_app]
        intro d
        rw [isIso_iff_bijective]
        exact ⟨fun a ↦ (hEmptyP d).elim
            ((pullback.fst (pullback.snd πy c) (simplicialRightConeDiagram.app K)).app d a),
          fun b ↦ (hEmptyP d).elim b⟩
      exact simplicialGeometricWeakEquivalences.of_isIso _

end FilteredColimitsAndCompactness

/-! ### Section 4: HTT Proposition 5.4.2.9 at arbitrary ambient universe `SSet.{max u v}` -/

section RankRaisingGeneral

open DiagramDecomposition

private def subposetNerveSubcomplexGen {A : Type u} [PartialOrder A] (S : Set A) :
    (nerve (ULift.{max u v} A)).Subcomplex where
  obj d := { c | ∀ i : Fin (d.unop.len + 1), (c.obj i).down ∈ S }
  map f _ hc i := hc (f.unop.toOrderHom i)

private def subposetNerveIsoGen {A : Type u} [PartialOrder A] (S : Set A) :
    nerve (ULift.{max u v} S) ≅ (subposetNerveSubcomplexGen.{u, v} S).toSSet := by
  let incl : ULift.{max u v} S ⥤ ULift.{max u v} A :=
    { obj s := ULift.up s.down.1
      map f := homOfLE f.down.down }
  let g : nerve (ULift.{max u v} S) ⟶ (subposetNerveSubcomplexGen.{u, v} S).toSSet :=
    Subcomplex.lift (nerveMap incl) (by
      rintro ⟨n⟩ _ ⟨c, rfl⟩ i
      exact (c.obj i).down.2)
  have hbij (d : SimplexCategoryᵒᵖ) : Function.Bijective (g.app d) := by
    rcases d with ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ n =>
      constructor
      · intro c₁ c₂ h
        have hv := congrArg Subtype.val h
        refine ComposableArrows.ext (fun i ↦ ULift.ext (Subtype.ext ?_)) (by subsingleton)
        exact congrArg (fun c : ComposableArrows (ULift.{max u v} A) n ↦ (c.obj i).down) hv
      · rintro ⟨c, hc⟩
        let c' : ComposableArrows (ULift.{max u v} S) n :=
          ComposableArrows.mkOfObjOfMapSucc (fun i ↦ ULift.up ⟨(c.obj i).down, hc i⟩)
            (fun i ↦ homOfLE (show ULift.up.{max u v, u} (⟨(c.obj i.castSucc).down, hc i.castSucc⟩ : S) ≤
                ULift.up.{max u v, u} (⟨(c.obj i.succ).down, hc i.succ⟩ : S) from
              leOfHom (c.map' i.1 (i.1 + 1) (Nat.le_succ _) i.isLt)))
        refine ⟨c', Subtype.ext ?_⟩
        refine ComposableArrows.ext (fun i ↦ ULift.ext ?_) (by subsingleton)
        change ((c'.obj i).down).1 = (c.obj i).down
        rfl
  let : IsIso g := (NatTrans.isIso_iff_isIso_app g).2 fun d ↦ (isIso_iff_bijective (f := g.app d)).2 (hbij d)
  exact asIso g

private theorem isKappaFiltered_uliftPosetGen_iff {A : Type u} [PartialOrder A]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] :
    IsKappaFiltered (nerve (ULift.{max u v} A)) κ ↔ IsCardinalFiltered A κ := by
  rw [isKappaFiltered_nerve_iff Fact.out]
  constructor
  · intro h
    refine ⟨fun {J} _ F hF ↦ ?_⟩
    have hSet : HasCardinalLT (Set.range (fun j ↦ ULift.up.{max u v} (F.obj j))) κ := by
      have hJ : HasCardinalLT J κ := hasCardinalLT_of_hasCardinalLT_arrow hF
      exact hJ.of_surjective (Set.rangeFactorization _) Set.rangeFactorization_surjective
    obtain ⟨b, hb⟩ := h _ hSet
    exact ⟨{ pt := b.down, ι.app j := homOfLE (show F.obj j ≤ b.down from hb _ ⟨j, rfl⟩) }⟩
  · intro h S hS
    let : IsCardinalFiltered A κ := h
    have hS' : HasCardinalLT (ULift.down '' S) κ :=
      hS.of_surjective (fun s : S ↦ (⟨s.1.down, s.1, s.2, rfl⟩ : ULift.down '' S))
        (by rintro ⟨a, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩)
    let m := IsCardinalFiltered.max (Subtype.val : (ULift.down '' S) → A) hS'
    refine ⟨ULift.up m, fun a ha ↦ ?_⟩
    have hle : a.down ≤ m :=
      leOfHom (IsCardinalFiltered.toMax (Subtype.val : (ULift.down '' S) → A) hS'
        ⟨a.down, a, ha, rfl⟩)
    exact hle

private theorem small_nerve_uliftPosetGen (A : Type u) [PartialOrder A] :
    FunctorToTypes.Small.{u} (nerve (ULift.{max u v} A)) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    change Small.{u} (ComposableArrows (ULift.{max u v} A) n)
    apply small_of_injective (f := fun (x : ComposableArrows (ULift.{max u v} A) n)
      (i : Fin (n + 1)) ↦ (x.obj i).down)
    intro x y h
    exact ComposableArrows.ext (fun i ↦ ULift.ext (congrFun h i)) (by subsingleton)

private theorem isKappaCompactObject_of_isColimitDiagram_smallCardinalGen
    {C L : SSet.{max u v}} {κ : Cardinal.{u}}
    (hC : HasSmallKappaFilteredColimits.{max u v, u, w} C κ)
    (hL : HasCardinalLT L.N κ)
    (p : simplicialRightCone L ⟶ C) (hp : IsColimitDiagram p)
    (hBase : ∀ l : L _⦋0⦌,
      IsKappaCompactObject.{max u v, u, w} κ
        ((simplicialRightConeDiagram.app L ≫ p).app (op ⦋0⦌) l)) :
    IsKappaCompactObject.{max u v, u, w} κ (colimitConeApex p) := by
  have h := IsKappaCompactObject.of_isColimitDiagram (κ := Cardinal.lift.{max u v} κ)
    (hasSmallKappaFilteredColimits_lift_iff.2 hC)
    ((hasCardinalLT_lift_iff L.N κ).2 hL) p hp
    (fun l ↦ isKappaCompactObject_lift_iff.2 (hBase l))
  exact isKappaCompactObject_lift_iff.1 h

private structure SmallPosetDiagramGen (B : SSet.{max u v}) (κ τ : Cardinal.{u}) where
  S : Set τ.out
  hCard : HasCardinalLT S τ
  instOrder : PartialOrder S
  hFilt : letI := instOrder; IsKappaFiltered (nerve (ULift.{max u v} S)) κ
  diag : letI := instOrder; nerve (ULift.{max u v} S) ⟶ B

set_option backward.isDefEq.respectTransparency false in
private theorem exists_subdiagram_decomposition_gen {X B : SSet.{max u v}} [X.Quasicategory]
    {κ τ : Cardinal.{u}} (hCol : HasSmallKappaFilteredColimits.{max u v, u, u} X κ)
    (hτ : τ.IsRegular) (hκτ : HasSharpCardinalBound κ τ)
    (f : B ⟶ X) (hComp : ∀ b : B _⦋0⦌, IsKappaCompactObject.{max u v, u, u} κ (f.app (op ⦋0⦌) b))
    (hGen : ∀ x : X _⦋0⦌, ∃ (K : SSet.{max u v}) (_ : FunctorToTypes.Small.{u} K)
      (_ : IsKappaFiltered K κ) (d : K ⟶ B) (c : simplicialRightCone K ⟶ X),
      simplicialRightConeDiagram.app K ≫ c = d ≫ f ∧ IsColimitDiagram c ∧
      Nonempty (SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
        SSet.HomotopyCategory.mk x))
    (x : X _⦋0⦌) :
    ∃ (I : Type u) (_ : PartialOrder I)
      (_ : IsKappaFiltered (nerve (ULift.{max u v} I)) τ)
      (c : simplicialRightCone (nerve (ULift.{max u v} I)) ⟶ X),
      IsColimitDiagram c ∧
      Nonempty (SSet.HomotopyCategory.mk (colimitConeApex c) ≅ SSet.HomotopyCategory.mk x) ∧
      ∀ i : I,
        ∃ (P : Type u) (_ : PartialOrder P)
          (_ : HasCardinalLT P τ) (_ : IsKappaFiltered (nerve (ULift.{max u v} P)) κ)
          (dP : nerve (ULift.{max u v} P) ⟶ B) (cP : simplicialRightCone (nerve (ULift.{max u v} P)) ⟶ X),
          simplicialRightConeDiagram.app _ ≫ cP = dP ≫ f ∧ IsColimitDiagram cP ∧
          colimitConeApex cP =
            (simplicialRightConeDiagram.app _ ≫ c).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up i)) ∧
          IsKappaCompactObject.{max u v, u, u} τ (colimitConeApex cP) := by
  let : Fact κ.IsRegular := ⟨hCol.isRegular⟩
  let : Fact τ.IsRegular := ⟨hτ⟩
  obtain ⟨K, hSmallK, hK, d, cK, hcd, hcK, ⟨eX⟩⟩ := hGen x
  let : FunctorToTypes.Small.{u} K := hSmallK
  let K₀ : SSet.{u} := FunctorToTypes.shrink.{u} K
  let eK : (SSet.uliftFunctor.{max u v, u}).obj K₀ ≅ K := IndAmbient.shrinkLiftIso.{u, max u v} K
  have hK₀ : IsKappaFiltered K₀ κ := by
    have h1 : IsKappaFiltered ((SSet.uliftFunctor.{max u v, u}).obj K₀) κ :=
      (isKappaFiltered_iff_of_iso eK κ).2 hK
    exact (isKappaFiltered_iff_shared _ _).2
      ((isKappaFiltered_ulift_iff K₀ κ).1 ((isKappaFiltered_iff_shared _ _).1 h1))
  obtain ⟨A, hPA, j₀, hAfilt, hj₀⟩ := exists_cofinal_filteredPoset hK₀
  let : PartialOrder A := hPA
  have hAcard : IsCardinalFiltered A κ := by
    refine ⟨fun {J} _ F hF ↦ ?_⟩
    have hSet : HasCardinalLT (Set.range F.obj) κ :=
      (hasCardinalLT_of_hasCardinalLT_arrow hF).of_surjective
        (Set.rangeFactorization F.obj) Set.rangeFactorization_surjective
    obtain ⟨b, hb⟩ := hAfilt _ hSet
    exact ⟨{ pt := b, ι.app j := homOfLE (hb _ ⟨j, rfl⟩) }⟩
  let eN : nerve (ULift.{max u v} A) ≅ (SSet.uliftFunctor.{max u v, u}).obj (nerve A) :=
    NatIso.ofComponents (fun ⟨d⟩ ↦ d.rec fun n ↦ Equiv.toIso
      { toFun c := ULift.up (ComposableArrows.mkOfObjOfMapSucc (fun i ↦ (c.obj i).down)
          (fun i ↦
            let h : c.obj i.castSucc ≤ c.obj i.succ :=
              leOfHom (c.map' i.1 (i.1 + 1) (Nat.le_succ _) i.isLt)
            homOfLE (show (c.obj i.castSucc).down ≤ (c.obj i.succ).down from h)))
        invFun c := ComposableArrows.mkOfObjOfMapSucc (fun i ↦ ULift.up (c.down.obj i))
          (fun i ↦
            let h : c.down.obj i.castSucc ≤ c.down.obj i.succ :=
              leOfHom (c.down.map' i.1 (i.1 + 1) (Nat.le_succ _) i.isLt)
            homOfLE (show ULift.up.{max u v, u} (c.down.obj i.castSucc) ≤
              ULift.up.{max u v, u} (c.down.obj i.succ) from h))
        left_inv c := ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)
        right_inv c := ULift.ext (ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)) })
      (by
        rintro ⟨d₁⟩ ⟨d₂⟩ f
        induction d₁ using SimplexCategory.rec with | _ n₁ =>
        induction d₂ using SimplexCategory.rec with | _ n₂ =>
        apply ConcreteCategory.hom_ext; intro c; apply ULift.ext
        exact ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton))
  let j : nerve (ULift.{max u v} A) ⟶ K :=
    eN.hom ≫ (SSet.uliftFunctor.{max u v, u}).map j₀ ≫ eK.hom
  have hjCof : IsCofinal j := by
    have hjLift : IsCofinal ((SSet.uliftFunctor.{max u v, u}).map j₀) :=
      (isCofinal_cofinalLift_iff.{u, max u v} j₀).2 hj₀
    exact (isCofinal_of_isIso eN.hom).comp (hjLift.comp (isCofinal_of_isIso eK.hom))
  let pA : nerve (ULift.{max u v} A) ⟶ B := j ≫ d
  let cA : simplicialRightCone (nerve (ULift.{max u v} A)) ⟶ X :=
    simplicialRightConeFunctor.map j ≫ cK
  have hcA : IsColimitDiagram cA := (hjCof.isColimitDiagram_reindex_iff cK).2 hcK
  have hcAbase : simplicialRightConeDiagram.app _ ≫ cA = pA ≫ f := by
    dsimp only [cA, pA]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality j, Category.assoc, hcd, Category.assoc]
    rfl
  have hcAapex : colimitConeApex cA = cK.app (op ⦋0⦌) (simplicialRightConeVertex K) := by
    have h1 : simplicialRightConePoint.app (nerve (ULift.{max u v} A)) ≫
        simplicialRightConeFunctor.map j = simplicialRightConePoint.app K :=
      (simplicialJoinInr_naturality j (𝟙 (Δ[0] : SSet.{max u v}))).trans (Category.id_comp _)
    have h2 := congrArg (fun g : (Δ[0] : SSet.{max u v}) ⟶ X ↦ SSet.yonedaEquiv g)
      (congrArg (· ≫ cK) h1)
    rw [Category.assoc] at h2
    refine h2.trans ?_
    rw [SSet.yonedaEquiv_comp]
    rfl
  let I : Type u := SmallFilteredSubposet A κ τ
  let : IsCardinalFiltered I τ := isCardinalFiltered_smallFilteredSubposet hκτ
  have hIfilt : IsKappaFiltered (nerve (ULift.{max u v} I)) τ :=
    isKappaFiltered_uliftPosetGen_iff.2 inferInstance
  let : IsDirectedOrder (ULift.{max u v} I) := ⟨fun a b ↦ by
    obtain ⟨S, hS, hSκ, hSτ⟩ := exists_small_filtered_superset hκτ (a.down.1 ∪ b.down.1)
      (hasCardinalLT_union hτ.aleph0_le a.down.2.2 b.down.2.2)
    exact ⟨ULift.up ⟨S, hSκ, hSτ⟩, fun _ hx ↦ hS (Set.mem_union_left _ hx),
      fun _ hx ↦ hS (Set.mem_union_right _ hx)⟩⟩
  let fam : ULift.{max u v} I →o (nerve (ULift.{max u v} A)).Subcomplex :=
    ⟨fun S ↦ subposetNerveSubcomplexGen S.down.1, fun _ _ h _ _ hc i ↦ h (hc i)⟩
  have hCover : (⨆ S : ULift.{max u v} I, fam S) = ⊤ := by
    refine top_unique fun d c _ ↦ ?_
    rcases d with ⟨d⟩
    induction d using SimplexCategory.rec with
    | _ n =>
      rw [Subfunctor.iSup_obj, Set.mem_iUnion]
      let pts : Set A := Set.range (fun i : Fin (n + 1) ↦ (c.obj i).down)
      have hpts : HasCardinalLT pts τ :=
        (hasCardinalLT_of_finite (Fin (n + 1)) τ hτ.aleph0_le).of_surjective
          (Set.rangeFactorization _) Set.rangeFactorization_surjective
      obtain ⟨S, hS, hSκ, hSτ⟩ := exists_small_filtered_superset hκτ pts hpts
      exact ⟨ULift.up ⟨S, hSκ, hSτ⟩, fun i ↦ hS ⟨i, rfl⟩⟩
  let F := subcomplexDiagram fam
  have hRight : IsRightAnodyne (nerveInclusion F) := by
    obtain ⟨hnd, hdeg⟩ := (simplexLiftConditions_subcomplexDiagram_iff fam).2 fun n σ ↦
      isWeaklyContractible_nerve_simplexLiftCategory_subcomplexDiagram fam hCover σ
    exact isRightAnodyne_nerveInclusion F hnd hdeg
  have hStage (S : ULift.{max u v} I) :
      ∃ q : simplicialRightCone (F.obj S).left ⟶ X,
        simplicialRightConeDiagram.app (F.obj S).left ≫ q = (F.obj S).hom ≫ (pA ≫ f) ∧
        IsColimitDiagram q := by
    let : IsCardinalFiltered S.down.1 κ := S.down.2.1
    let eS := subposetNerveIsoGen.{u, v} S.down.1
    have hSfilt : IsKappaFiltered (F.obj S).left κ :=
      (isKappaFiltered_iff_of_iso eS κ).1 (isKappaFiltered_uliftPosetGen_iff.2 inferInstance)
    let : FunctorToTypes.Small.{u} (F.obj S).left := fun d ↦
      @small_of_injective _ _ (small_nerve_uliftPosetGen.{u, v} S.down.1 d) (eS.inv.app d)
        (ConcreteCategory.bijective_of_isIso (eS.inv.app d)).1
    exact hCol.exists_colimit hSfilt ((F.obj S).hom ≫ (pA ≫ f))
  choose qS hqSbase hqScol using hStage
  obtain ⟨r, hrPrefix, hrCone⟩ := exists_decomposition_extension F (pA ≫ f) qS hqSbase hqScol
  let vA := (simplicialUndercategoryVertexEquiv (pA ≫ f)).symm ⟨cA, hcAbase⟩
  have hvAinit : SimplicialMap.IsHInitial vA :=
    (isInfinityColimit_iff_isHInitial (pA ≫ f) vA).1
      ((isInfinityColimit_iff_isColimitDiagram (pA ≫ f) vA).2 (by simpa [vA] using hcA))
  have hvAproj : (simplicialUndercategoryProjection (pA ≫ f)).app (op ⦋0⦌) vA =
      colimitConeApex cA := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryProjection_homEquiv,
      ← simplicialUndercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  obtain ⟨vI, hvIproj, hvIinit⟩ :=
    (exists_colimit_at_iff F (pA ≫ f) r hrPrefix (fun S ↦ (hrCone S).symm ▸ hqScol S)
      hRight (colimitConeApex cA)).1 ⟨vA, hvAproj, hvAinit⟩
  let cI : simplicialRightCone (nerve (ULift.{max u v} I)) ⟶ X :=
    (simplicialUndercategoryVertexEquiv (nerveInclusion F ≫ r) vI).val
  have hcIbase : simplicialRightConeDiagram.app _ ≫ cI = nerveInclusion F ≫ r :=
    (simplicialUndercategoryVertexEquiv (nerveInclusion F ≫ r) vI).property
  have hcIcol : IsColimitDiagram cI :=
    (isInfinityColimit_iff_isColimitDiagram _ vI).1 ((isInfinityColimit_iff_isHInitial _ vI).2 hvIinit)
  have hcIapex : colimitConeApex cI = colimitConeApex cA := by
    have h1 : (simplicialUndercategoryProjection (nerveInclusion F ≫ r)).app (op ⦋0⦌) vI =
        colimitConeApex cI := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryProjection_homEquiv,
        ← simplicialUndercategoryVertexEquiv_apply_val]
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
    exact h1.symm.trans hvIproj
  refine ⟨I, inferInstance, hIfilt, cI, hcIcol, ⟨eqToIso (congrArg SSet.HomotopyCategory.mk
    (hcIapex.trans hcAapex)) ≪≫ eX⟩, fun i ↦ ?_⟩
  let S : ULift.{max u v} I := ULift.up i
  let : IsCardinalFiltered S.down.1 κ := S.down.2.1
  let eS := subposetNerveIsoGen.{u, v} S.down.1
  let dP : nerve (ULift.{max u v} S.down.1) ⟶ B := eS.hom ≫ (F.obj S).hom ≫ pA
  let cP : simplicialRightCone (nerve (ULift.{max u v} S.down.1)) ⟶ X :=
    simplicialRightConeFunctor.map eS.hom ≫ qS S
  have hcPbase : simplicialRightConeDiagram.app _ ≫ cP = dP ≫ f := by
    dsimp only [cP, dP]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality eS.hom, Category.assoc]
    change eS.hom ≫ simplicialRightConeDiagram.app (F.obj S).left ≫ qS S = _
    rw [hqSbase S]
    simp only [pA, j, Category.assoc]
  have hcPcol : IsColimitDiagram cP :=
    ((isCofinal_of_isIso eS.hom).isColimitDiagram_reindex_iff (qS S)).2 (hqScol S)
  have hcPapex : colimitConeApex cP =
      (simplicialRightConeDiagram.app _ ≫ cI).app (op ⦋0⦌) (nerveEquiv.symm S) := by
    have h1 : colimitConeApex cP = colimitConeApex (qS S) := by
      have hp : simplicialRightConePoint.app (nerve (ULift.{max u v} S.down.1)) ≫
          simplicialRightConeFunctor.map eS.hom =
          simplicialRightConePoint.app (F.obj S).left :=
        (simplicialJoinInr_naturality eS.hom (𝟙 (Δ[0] : SSet.{max u v}))).trans (Category.id_comp _)
      exact congrArg SSet.yonedaEquiv (by
        change simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map eS.hom ≫ qS S = _
        rw [← Category.assoc, hp]; rfl)
    have h2 : colimitConeApex (qS S) =
        (nerveInclusion F ≫ r).app (op ⦋0⦌) (nerveEquiv.symm S) := by
      rw [← hrCone S]
      change SSet.yonedaEquiv (simplicialRightConePoint.app (F.obj S).left ≫ coneMap F S ≫ r) = _
      rw [SSet.yonedaEquiv_comp]
      change r.app (op ⦋0⦌) ((coneMap F S).app (op ⦋0⦌) (simplicialRightConeVertex (F.obj S).left)) =
        r.app (op ⦋0⦌) ((nerveInclusion F).app (op ⦋0⦌) (nerveEquiv.symm S))
      congr 1
      exact (coneMap_vertex F S).trans rfl
    rw [h1, h2, ← hcIbase]
    rfl
  have hcPcomp : IsKappaCompactObject.{max u v, u, u} τ (colimitConeApex cP) :=
    isKappaCompactObject_of_isColimitDiagram_smallCardinalGen (hCol.of_le hτ hκτ.le)
      (hasCardinalLT_nerve_of_partialOrder hτ.aleph0_le
        (S.down.2.2.of_injective ULift.down ULift.down_injective)) cP hcPcol fun v ↦ by
      have hv : (simplicialRightConeDiagram.app _ ≫ cP).app (op ⦋0⦌) v =
          f.app (op ⦋0⦌) (dP.app (op ⦋0⦌) v) := by rw [hcPbase]; rfl
      rw [hv]
      exact (hComp (dP.app (op ⦋0⦌) v)).of_le hτ hκτ.le
  exact ⟨S.down.1, inferInstance, S.down.2.2,
    isKappaFiltered_uliftPosetGen_iff.2 S.down.2.1,
    dP, cP, hcPbase, hcPcol, hcPapex, hcPcomp⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.4.2.9** at arbitrary ambient universe `SSet.{max u v}`: if `X` is locally
`u`-small and `κ`-accessible, and `τ : Cardinal.{u}` is a regular cardinal with
`HasSharpCardinalBound κ τ`, then `X` is `τ`-accessible. -/
theorem IsKappaAccessibleQuasicategory.of_hasSharpCardinalBound_general
    {X : SSet.{max u v}} {κ τ : Cardinal.{u}}
    (hLoc : IsLocallySmallQuasicategory.{u, max u v} X)
    (hAcc : IsKappaAccessibleQuasicategory.{max u v, u, u} X κ)
    (hτ : τ.IsRegular) (hκτ : HasSharpCardinalBound κ τ) :
    IsKappaAccessibleQuasicategory.{max u v, u, u} X τ := by
  let : Fact τ.IsRegular := ⟨hτ⟩
  obtain ⟨hCol, B, hBq, hSmallB, f, hf, hComp, hGen⟩ := hAcc
  let : X.Quasicategory := hCol.quasicategory
  let : B.Quasicategory := hBq
  let : FunctorToTypes.Small.{u} B := hSmallB
  have hColτ : HasSmallKappaFilteredColimits.{max u v, u, u} X τ :=
    hCol.of_le hτ hκτ.le
  let Idx := SmallPosetDiagramGen.{u, v} B κ τ
  have hSmallIdx : Small.{u} Idx := by
    have hSmallHom (P : Type u) [PartialOrder P] :
        Small.{u} (nerve (ULift.{max u v} P) ⟶ B) := by
      let : FunctorToTypes.Small.{u} (nerve (ULift.{max u v} P)) := small_nerve_uliftPosetGen P
      let : ∀ n : ℕ, Small.{u} ((nerve (ULift.{max u v} P)) _⦋n⦌ → B _⦋n⦌) := fun n ↦
        let _ : Small.{u} ((nerve (ULift.{max u v} P)) _⦋n⦌) := inferInstance
        let _ : Small.{u} (B _⦋n⦌) := inferInstance
        inferInstance
      exact small_of_injective
        (f := fun (g : nerve (ULift.{max u v} P) ⟶ B) (n : ℕ) (x : (nerve (ULift.{max u v} P)) _⦋n⦌) ↦
          g.app (op ⦋n⦌) x)
        (fun g₁ g₂ h ↦ by
          apply SSet.hom_ext; rintro ⟨d⟩
          induction d using SimplexCategory.rec with
          | _ n => apply ConcreteCategory.hom_ext; intro x; exact congrFun (congrFun h n) x)
    let Target := Σ (S : Set τ.out) (hP : PartialOrder S),
      @nerve (ULift.{max u v} S) (letI := hP; inferInstance) ⟶ B
    let : ∀ (S : Set τ.out) (hP : PartialOrder S),
        Small.{u} (@nerve (ULift.{max u v} S) (letI := hP; inferInstance) ⟶ B) :=
      fun S hP ↦ letI := hP; hSmallHom S
    have hInj : Function.Injective (fun t : Idx ↦ (⟨t.S, t.instOrder, t.diag⟩ : Target)) := by
      rintro ⟨S₁, hC₁, hP₁, hF₁, d₁⟩ ⟨S₂, hC₂, hP₂, hF₂, d₂⟩ h
      have hS : S₁ = S₂ := congrArg Sigma.fst h
      subst hS
      have hP : hP₁ = hP₂ := eq_of_heq (Sigma.mk.inj h).2 |> fun h' ↦ congrArg Sigma.fst h'
      subst hP
      have hd : d₁ = d₂ := by
        have h' := eq_of_heq (Sigma.mk.inj h).2
        exact eq_of_heq (Sigma.mk.inj h').2
      subst hd
      rfl
    exact small_of_injective hInj
  let chooseCone (t : Idx) :
      letI := t.instOrder
      { c : simplicialRightCone (nerve (ULift.{max u v} t.S)) ⟶ X //
        simplicialRightConeDiagram.app _ ≫ c = t.diag ≫ f ∧ IsColimitDiagram c } := by
    letI := t.instOrder
    let : FunctorToTypes.Small.{u} (nerve (ULift.{max u v} t.S)) := small_nerve_uliftPosetGen t.S
    have hEx := hCol.exists_colimit t.hFilt (t.diag ≫ f)
    exact ⟨hEx.choose, hEx.choose_spec⟩
  let rep (t : Idx) : X _⦋0⦌ := letI := t.instOrder; colimitConeApex (chooseCone t).1
  have hRepComp (t : Idx) : IsKappaCompactObject.{max u v, u, u} τ (rep t) := by
    let : PartialOrder t.S := t.instOrder
    have hN : HasCardinalLT (nerve (ULift.{max u v} t.S)).N τ :=
      hasCardinalLT_nerve_of_partialOrder hτ.aleph0_le
        (t.hCard.of_injective ULift.down ULift.down_injective)
    refine isKappaCompactObject_of_isColimitDiagram_smallCardinalGen hColτ hN
      (chooseCone t).1 (chooseCone t).2.2 fun l ↦ ?_
    rw [(chooseCone t).2.1]
    exact (hComp (t.diag.app (op ⦋0⦌) l)).of_le hτ hκτ.le
  let S : Set (X _⦋0⦌) := Set.range rep
  let : Small.{u} S := small_range rep
  let P_small : ObjectProperty X.HomotopyCategory := fun v ↦ SSet.HomotopyCategory.objEquiv v ∈ S
  let P_rep : ObjectProperty X.HomotopyCategory :=
    fun v ↦ ∃ t : Idx, Nonempty (v ≅ SSet.HomotopyCategory.mk (rep t))
  let F_small := fullSubcategory X P_small
  let F_rep := fullSubcategory X P_rep
  have hSmallF : IsEssentiallySmallQuasicategory.{u} F_small.toSSet :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall X).1 hLoc S inferInstance
  obtain ⟨Bτ, hSmallBτ, hBτq, eSmall, heSmall⟩ := hSmallF
  let : Bτ.Quasicategory := hBτq
  let : FunctorToTypes.Small.{u} Bτ := hSmallBτ
  let : InnerFibration F_small.ι := innerFibration_fullSubcategory_ι P_small
  let : InnerFibration F_rep.ι := innerFibration_fullSubcategory_ι P_rep
  let : F_small.toSSet.Quasicategory := quasicategory_of_innerFibration F_small.ι
  let : F_rep.toSSet.Quasicategory := quasicategory_of_innerFibration F_rep.ι
  have hLe : F_small ≤ F_rep := by
    intro d x hx
    rw [mem_fullSubcategory_obj] at hx ⊢
    intro v
    rcases hx v with ⟨t, ht⟩
    exact ⟨t, ⟨eqToIso (congrArg SSet.HomotopyCategory.mk ht.symm)⟩⟩
  let j : F_small.toSSet ⟶ F_rep.toSSet := Subcomplex.homOfLE hLe
  have hj_cat : categoricalEquivalences j := by
    rw [LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse]
    refine ⟨⟨fun v ↦ ?_⟩, fun x y ↦ ?_⟩
    · let vX := SSet.HomotopyCategory.objEquiv v
      have hvProp : P_rep (SSet.HomotopyCategory.mk vX.val) :=
        (mem_fullSubcategory_obj_zero P_rep vX.val).1 vX.property
      obtain ⟨t, ⟨eV⟩⟩ := hvProp
      obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P_rep).ordinary
      let w : F_small.toSSet _⦋0⦌ :=
        ⟨rep t, (mem_fullSubcategory_obj_zero P_small (rep t)).2 ⟨t, rfl⟩⟩
      refine ⟨SSet.HomotopyCategory.mk w, ⟨?_⟩⟩
      have hEq1 : (SSet.mapHomotopyCategory F_rep.ι).obj
          ((SSet.mapHomotopyCategory j).obj (SSet.HomotopyCategory.mk w)) =
          SSet.HomotopyCategory.mk (rep t) := rfl
      have hEq2 : (SSet.mapHomotopyCategory F_rep.ι).obj v =
          SSet.HomotopyCategory.mk vX.val := by
        have hv' : v = SSet.HomotopyCategory.mk vX :=
          (SSet.HomotopyCategory.objEquiv.symm_apply_apply v).symm
        rw [hv']; rfl
      exact ff.preimageIso (eqToIso hEq1 ≪≫ eV.symm ≪≫ eqToIso hEq2.symm)
    · let mJ := LeanFormalizations.Quasicategories.rightMappingSpaceMap j x y
      let mR := LeanFormalizations.Quasicategories.rightMappingSpaceMap F_rep.ι
        (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
      let mS := LeanFormalizations.Quasicategories.rightMappingSpaceMap F_small.ι x y
      have h1 : IsIso mS := isIso_rightMappingSpaceMap_fullSubcategory_ι P_small x y
      have h2 : IsIso mR := isIso_rightMappingSpaceMap_fullSubcategory_ι P_rep
        (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
      have hCompMap : mJ ≫ mR = mS :=
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp j F_rep.ι x y).symm
      have hJiso : IsIso mJ := by
        refine ⟨⟨mR ≫ inv mS, ?_, ?_⟩⟩
        · rw [← Category.assoc, hCompMap, IsIso.hom_inv_id]
        · apply (cancel_mono mR).1
          rw [Category.assoc, Category.assoc, hCompMap, IsIso.inv_hom_id, Category.comp_id,
            Category.id_comp]
      exact hasSimplicialHomotopyInverse_of_isIso mJ
  let eRep : Bτ ⟶ F_rep.toSSet := eSmall ≫ j
  have heRep : categoricalEquivalences eRep :=
    categoricalEquivalences.comp_mem _ _ heSmall hj_cat
  let fτ : Bτ ⟶ X := eRep ≫ F_rep.ι
  have hfτ : SimplicialMap.IsFullyFaithful fτ := by
    rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
    intro x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (eRep.app (op ⦋0⦌) x) (eRep.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (fτ.app (op ⦋0⦌) x) (fτ.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have h1 := ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
      eRep).1 heRep).2 x y
    have h2 : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap F_rep.ι
        (eRep.app (op ⦋0⦌) x) (eRep.app (op ⦋0⦌) y)) :=
      isIso_rightMappingSpaceMap_fullSubcategory_ι P_rep _ _
    have h1Iso : IsIso (toKanHomotopyCategory.{max u v}.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap eRep x y)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h1
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp, Functor.map_comp]
    infer_instance
  have hCompτ (b : Bτ _⦋0⦌) : IsKappaCompactObject.{max u v, u, u} τ (fτ.app (op ⦋0⦌) b) := by
    have hb : P_rep (SSet.HomotopyCategory.mk (fτ.app (op ⦋0⦌) b)) :=
      (mem_fullSubcategory_obj_zero P_rep _).1 (eRep.app (op ⦋0⦌) b).property
    obtain ⟨t, ⟨et⟩⟩ := hb
    exact (hRepComp t).of_iso et.symm
  obtain ⟨gRep, _, hgRep_eRep⟩ := (categoricalEquivalences_iff_exists_inverse eRep).1 heRep
  have hgRep_hom : AreHomotopic (gRep ≫ eRep) (𝟙 F_rep.toSSet) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgRep_eRep
  refine ⟨hColτ, Bτ, inferInstance, inferInstance, fτ, hfτ, hCompτ, fun x ↦ ?_⟩
  obtain ⟨I, hPI, hIfilt, cI, hcIcol, ⟨eI⟩, hStage⟩ :=
    exists_subdiagram_decomposition_gen hCol hτ hκτ f hComp hGen x
  let : PartialOrder I := hPI
  let : FunctorToTypes.Small.{u} (nerve (ULift.{max u v} I)) := small_nerve_uliftPosetGen I
  let dI : nerve (ULift.{max u v} I) ⟶ X := simplicialRightConeDiagram.app _ ≫ cI
  have hdI_mem (k : (nerve (ULift.{max u v} I)) _⦋0⦌) :
      P_rep (SSet.HomotopyCategory.mk (dI.app (op ⦋0⦌) k)) := by
    let i : I := (nerveEquiv k).down
    have hk : nerveEquiv.symm (ULift.up i) = k := Equiv.symm_apply_apply nerveEquiv k
    obtain ⟨P, hPP, hPcard, hPfilt, dP, cP, hcPbase, hcPcol, hcPapex, _⟩ := hStage i
    let : PartialOrder P := hPP
    have hEmb : Cardinal.mk P ≤ Cardinal.mk τ.out := by
      have h1 : Cardinal.mk P < τ := by simpa [HasCardinalLT] using hPcard
      rw [Cardinal.mk_out]; exact h1.le
    obtain ⟨⟨ιP, hιP⟩⟩ := (Cardinal.le_def P τ.out).1 hEmb
    let S₀ : Set τ.out := Set.range ιP
    let ePS : P ≃ S₀ := Equiv.ofInjective ιP hιP
    have hS₀card : HasCardinalLT S₀ τ := hPcard.of_injective ePS.symm ePS.symm.injective
    let instS₀ : PartialOrder S₀ := PartialOrder.lift ePS.symm ePS.symm.injective
    let eOrder : ULift.{max u v} P ≃o ULift.{max u v} S₀ :=
      { toFun u := ULift.up (ePS u.down)
        invFun u := ULift.up (ePS.symm u.down)
        left_inv u := by cases u; simp
        right_inv u := by cases u; simp
        map_rel_iff' := by
          intro a b
          change ePS.symm (ePS a.down) ≤ ePS.symm (ePS b.down) ↔ a.down ≤ b.down
          simp }
    let eNerve : nerve (ULift.{max u v} P) ≅ nerve (ULift.{max u v} S₀) :=
      { hom := nerveMap eOrder.monotone.functor
        inv := nerveMap eOrder.symm.monotone.functor
        hom_inv_id := by
          apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
          exact ComposableArrows.ext (fun i ↦ eOrder.left_inv _) (by subsingleton)
        inv_hom_id := by
          apply SSet.hom_ext; rintro ⟨d⟩; apply ConcreteCategory.hom_ext; intro x
          exact ComposableArrows.ext (fun i ↦ eOrder.right_inv _) (by subsingleton) }
    have hS₀filt : IsKappaFiltered (nerve (ULift.{max u v} S₀)) κ :=
      (isKappaFiltered_iff_of_iso eNerve κ).1 hPfilt
    let t : Idx := ⟨S₀, hS₀card, instS₀, hS₀filt, eNerve.inv ≫ dP⟩
    let cP' : simplicialRightCone (nerve (ULift.{max u v} S₀)) ⟶ X :=
      simplicialRightConeFunctor.map eNerve.inv ≫ cP
    have hcP'_col : IsColimitDiagram cP' := by
      let : IsIso eNerve.inv := Iso.isIso_inv eNerve
      exact ((isCofinal_of_isIso eNerve.inv).isColimitDiagram_reindex_iff cP).2 hcPcol
    have hcP'_base : simplicialRightConeDiagram.app _ ≫ cP' = (eNerve.inv ≫ dP) ≫ f := by
      dsimp only [cP']
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality eNerve.inv, Category.assoc,
        hcPbase, Category.assoc]
      rfl
    have hSameBase : AreHomotopic (simplicialRightConeDiagram.app _ ≫ cP')
        (simplicialRightConeDiagram.app _ ≫ (chooseCone t).1) := by
      rw [hcP'_base, (chooseCone t).2.1]
      exact AreHomotopic.refl _
    obtain ⟨eApex⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base hcP'_col (chooseCone t).2.2 hSameBase
    have hApexEq : colimitConeApex cP' = dI.app (op ⦋0⦌) k := by
      have h1 : colimitConeApex cP' = colimitConeApex cP := by
        have hp : simplicialRightConePoint.app (nerve (ULift.{max u v} S₀)) ≫
            simplicialRightConeFunctor.map eNerve.inv =
            simplicialRightConePoint.app (nerve (ULift.{max u v} P)) :=
          (simplicialJoinInr_naturality eNerve.inv (𝟙 (Δ[0] : SSet.{max u v}))).trans (Category.id_comp _)
        exact congrArg SSet.yonedaEquiv (by
          change simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map eNerve.inv ≫ cP = _
          rw [← Category.assoc, hp]; rfl)
      rw [h1, hcPapex, hk]
      rfl
    exact ⟨t, ⟨eqToIso (congrArg SSet.HomotopyCategory.mk hApexEq.symm) ≪≫ eApex⟩⟩
  let dI_F : nerve (ULift.{max u v} I) ⟶ F_rep.toSSet :=
    Subcomplex.lift dI (by
      rintro d s ⟨y, rfl⟩
      rw [mem_fullSubcategory_obj]
      intro v
      have hNat := ConcreteCategory.congr_hom (dI.naturality v.op) y
      change P_rep (SSet.HomotopyCategory.mk ((dI.app d ≫ X.map v.op) y))
      rw [← hNat]
      exact hdI_mem _)
  have hdI_F_ι : dI_F ≫ F_rep.ι = dI := Subcomplex.lift_ι dI _
  let dI_B : nerve (ULift.{max u v} I) ⟶ Bτ := dI_F ≫ gRep
  obtain ⟨cI', hcI'_base, hcI'_col⟩ := hColτ.exists_colimit hIfilt (dI_B ≫ fτ)
  have hBaseHom : AreHomotopic (simplicialRightConeDiagram.app _ ≫ cI')
      (simplicialRightConeDiagram.app _ ≫ cI) := by
    rw [hcI'_base]
    change AreHomotopic (dI_F ≫ (gRep ≫ eRep) ≫ F_rep.ι) dI
    rw [← hdI_F_ι]
    have h1 := (hgRep_hom.comp_right F_rep.ι).comp_left dI_F
    simpa only [Category.id_comp, Category.assoc] using h1
  obtain ⟨eI'⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base hcI'_col hcIcol hBaseHom
  exact ⟨nerve (ULift.{max u v} I), inferInstance, hIfilt, dI_B, cI', hcI'_base, hcI'_col,
    ⟨eI' ≪≫ eI⟩⟩

end RankRaisingGeneral

/-! ### Section 5: HTT Lemma 5.4.7.1 — Accessibility of small coproducts -/

section MainTheorems

variable {A : Type u} (C : A → SSet.{max u v})

set_option backward.isDefEq.respectTransparency false in
/-- Fixed-cardinal form of HTT Lemma 5.4.7.1: for any regular cardinal `κ : Cardinal.{u}` and any
`u`-small family `C : A → SSet.{max u v}` of quasicategories (including empty `A`), `∐ C` is
`κ`-accessible if and only if each `C α` is `κ`-accessible. -/
theorem isKappaAccessibleQuasicategory_sigmaObj_iff [∀ α : A, (C α).Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaAccessibleQuasicategory.{max u v, u, u} (∐ C) κ ↔
      ∀ α : A, IsKappaAccessibleQuasicategory.{max u v, u, u} (C α) κ := by
  constructor
  · rintro ⟨hCol, B, hBq, hBs, f, hfFF, hfComp, hGen⟩ α
    let : B.Quasicategory := hBq
    let : FunctorToTypes.Small.{u} B := hBs
    have hColα : HasSmallKappaFilteredColimits.{max u v, u, u} (C α) κ :=
      ((hasSmallKappaFilteredColimits_sigmaObj_iff C κ).1 hCol).2 α
    let Pα : ObjectProperty B.HomotopyCategory :=
      fun b ↦ sigmaComp C (op ⦋0⦌) (f.app (op ⦋0⦌) (SSet.HomotopyCategory.objEquiv b)) = α
    let Bα := fullSubcategory B Pα
    let : InnerFibration Bα.ι := innerFibration_fullSubcategory_ι Pα
    have hBαq : Bα.toSSet.Quasicategory := quasicategory_of_innerFibration Bα.ι
    have hBαs : FunctorToTypes.Small.{u} Bα.toSSet := fun d ↦
      @small_of_injective _ _ (hBs d) Subtype.val Subtype.val_injective
    have hFactorVert (b : Bα.toSSet _⦋0⦌) :
        sigmaComp C (op ⦋0⦌) ((Bα.ι ≫ f).app (op ⦋0⦌) b) = α :=
      (mem_fullSubcategory_obj_zero Pα b.val).1 b.property
    obtain ⟨fα, hfα, _⟩ := existsUnique_factor_sigma_ι C (Bα.ι ≫ f) α hFactorVert
    have hfαFF : SimplicialMap.IsFullyFaithful fα := by
      rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap]
      intro x y
      let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
      let : (rightMappingSpace (Bα.ι.app (op ⦋0⦌) x) (Bα.ι.app (op ⦋0⦌) y)).KanComplex :=
        rightMappingSpace_kanComplex _ _
      let : (rightMappingSpace (fα.app (op ⦋0⦌) x) (fα.app (op ⦋0⦌) y)).KanComplex :=
        rightMappingSpace_kanComplex _ _
      let : (rightMappingSpace ((fα ≫ Sigma.ι C α).app (op ⦋0⦌) x)
          ((fα ≫ Sigma.ι C α).app (op ⦋0⦌) y)).KanComplex :=
        rightMappingSpace_kanComplex _ _
      let : (rightMappingSpace ((Bα.ι ≫ f).app (op ⦋0⦌) x)
          ((Bα.ι ≫ f).app (op ⦋0⦌) y)).KanComplex :=
        rightMappingSpace_kanComplex _ _
      let : IsIso (rightMappingSpaceMap (Sigma.ι C α) (fα.app (op ⦋0⦌) x) (fα.app (op ⦋0⦌) y)) :=
        isIso_rightMappingSpaceMap_sigma_ι C α _ _
      have hComp1 : rightMappingSpaceMap fα x y ≫
            rightMappingSpaceMap (Sigma.ι C α) (fα.app (op ⦋0⦌) x) (fα.app (op ⦋0⦌) y) =
          rightMappingSpaceMap (fα ≫ Sigma.ι C α) x y :=
        (rightMappingSpaceMap_comp_book fα (Sigma.ι C α) x y).symm
      have hComp2 : rightMappingSpaceMap Bα.ι x y ≫
            rightMappingSpaceMap f (Bα.ι.app (op ⦋0⦌) x) (Bα.ι.app (op ⦋0⦌) y) =
          rightMappingSpaceMap (Bα.ι ≫ f) x y :=
        (rightMappingSpaceMap_comp_book Bα.ι f x y).symm
      have hBαIso : IsIso (rightMappingSpaceMap Bα.ι x y) := by
        have hS := isIso_rightMappingSpaceMap_fullSubcategory_ι Pα x y
        have hNat := rightMappingSpaceIso_naturality Bα.ι x y
        have hEq : rightMappingSpaceMap Bα.ι x y =
            (rightMappingSpaceIso x y).hom ≫
              LeanFormalizations.Quasicategories.rightMappingSpaceMap Bα.ι x y ≫
              (rightMappingSpaceIso (Bα.ι.app (op ⦋0⦌) x) (Bα.ι.app (op ⦋0⦌) y)).inv := by
          rw [← Category.assoc, ← hNat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rw [hEq]
        infer_instance
      have hBαf : HasSimplicialHomotopyInverse (rightMappingSpaceMap (Bα.ι ≫ f) x y) := by
        rw [← hComp2]
        exact (geometricEquivalence_iff_homotopyInverse _).1
          (simplicialGeometricWeakEquivalences.comp_mem _ _
            (simplicialGeometricWeakEquivalences.of_isIso _)
            (simplicialGeometricWeakEquivalences_of_homotopyInverse
              ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap f).1
                hfFF (Bα.ι.app (op ⦋0⦌) x) (Bα.ι.app (op ⦋0⦌) y))))
      have hMapEq : rightMappingSpaceMap fα x y =
          rightMappingSpaceMap (fα ≫ Sigma.ι C α) x y ≫
            inv (rightMappingSpaceMap (Sigma.ι C α) (fα.app (op ⦋0⦌) x) (fα.app (op ⦋0⦌) y)) := by
        rw [← hComp1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rw [hMapEq]
      have hEqW : simplicialGeometricWeakEquivalences (rightMappingSpaceMap (fα ≫ Sigma.ι C α) x y) := by
        rw [hfα]
        exact simplicialGeometricWeakEquivalences_of_homotopyInverse hBαf
      exact (geometricEquivalence_iff_homotopyInverse _).1
        (simplicialGeometricWeakEquivalences.comp_mem _ _ hEqW
          (simplicialGeometricWeakEquivalences.of_isIso _))
    have hfαComp (b : Bα.toSSet _⦋0⦌) : IsKappaCompactObject.{max u v, u, u} κ (fα.app (op ⦋0⦌) b) := by
      rw [← isKappaCompactObject_sigma_ι_iff C hCol α]
      have hEq : (Sigma.ι C α).app (op ⦋0⦌) (fα.app (op ⦋0⦌) b) = f.app (op ⦋0⦌) (Bα.ι.app (op ⦋0⦌) b) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hfα (op ⦋0⦌)) b
      rw [hEq]
      exact hfComp (Bα.ι.app (op ⦋0⦌) b)
    refine ⟨hColα, Bα.toSSet, hBαq, hBαs, fα, hfαFF, hfαComp, fun x ↦ ?_⟩
    obtain ⟨K, hKs, hKf, d, c, hcd, hcCol, ⟨eIso⟩⟩ := hGen ((Sigma.ι C α).app (op ⦋0⦌) x)
    let β := sigmaComp C (op ⦋0⦌) (c.app (op ⦋0⦌) (simplicialRightConeVertex K))
    have hβα : β = α :=
      (sigmaComp_eq_of_homotopyCategory_hom C eIso.hom).trans (sigmaComp_ι C (op ⦋0⦌) α x)
    obtain ⟨c₀, hc₀, _⟩ := existsUnique_factor_sigma_ι_rightCone C c
    let cα : simplicialRightCone K ⟶ C α := c₀ ≫ eqToHom (congrArg C hβα)
    have hcα : cα ≫ Sigma.ι C α = c := by
      dsimp only [cα]
      rw [Category.assoc, eqToHom_sigma_ι C hβα, hc₀]
    have hdMem (k : K _⦋0⦌) : Pα (SSet.HomotopyCategory.mk (d.app (op ⦋0⦌) k)) := by
      change sigmaComp C (op ⦋0⦌) ((d ≫ f).app (op ⦋0⦌) k) = α
      rw [← hcd, ← hcα]
      exact sigmaComp_ι C (op ⦋0⦌) α ((simplicialRightConeDiagram.app K ≫ cα).app (op ⦋0⦌) k)
    let dα : K ⟶ Bα.toSSet :=
      Subcomplex.lift d (by
        rintro d' s ⟨y, rfl⟩
        rw [mem_fullSubcategory_obj]
        intro v
        have hNat := ConcreteCategory.congr_hom (d.naturality v.op) y
        change Pα (SSet.HomotopyCategory.mk ((d.app d' ≫ B.map v.op) y))
        rw [← hNat]
        exact hdMem _)
    have hdα_ι : dα ≫ Bα.ι = d := Subcomplex.lift_ι d _
    have hcdα : simplicialRightConeDiagram.app K ≫ cα = dα ≫ fα := by
      apply (cancel_mono (Sigma.ι C α)).1
      rw [Category.assoc, hcα, hcd, Category.assoc, hfα, ← Category.assoc, hdα_ι]
    have hcαCol : IsColimitDiagram cα :=
      (isColimitDiagram_comp_sigma_ι_iff C hKf.nonempty_vertices α cα).1 (hcα.symm ▸ hcCol)
    obtain ⟨ffι⟩ := (isFullyFaithful_sigma_ι C α).ordinary
    have hApexEq : (SSet.mapHomotopyCategory (Sigma.ι C α)).obj
        (SSet.HomotopyCategory.mk (cα.app (op ⦋0⦌) (simplicialRightConeVertex K))) =
        SSet.HomotopyCategory.mk (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
      change SSet.HomotopyCategory.mk ((cα ≫ Sigma.ι C α).app (op ⦋0⦌) _) = _
      rw [hcα]
    have hxEq : (SSet.mapHomotopyCategory (Sigma.ι C α)).obj (SSet.HomotopyCategory.mk x) =
        SSet.HomotopyCategory.mk ((Sigma.ι C α).app (op ⦋0⦌) x) := rfl
    exact ⟨K, hKs, hKf, dα, cα, hcdα, hcαCol,
      ⟨ffι.preimageIso (eqToIso hApexEq ≪≫ eIso ≪≫ eqToIso hxEq.symm)⟩⟩
  · intro h
    have hCol : HasSmallKappaFilteredColimits.{max u v, u, u} (∐ C) κ :=
      (hasSmallKappaFilteredColimits_sigmaObj_iff C κ).2 ⟨hκ, fun α ↦ (h α).1⟩
    choose B hBq hBs f hfFF hfComp hGen using fun α ↦ (h α).2
    let : ∀ α : A, (B α).Quasicategory := hBq
    have hSmallB : FunctorToTypes.Small.{u} (∐ B) := by
      intro d
      let (α : A) : Small.{u} ((B α).obj d) := hBs α d
      exact small_of_injective (sigmaObjEquiv B d).injective
    refine ⟨hCol, ∐ B, inferInstance, hSmallB, Limits.Sigma.map f,
      isFullyFaithful_sigmaMap C f hfFF, ?_, ?_⟩
    · intro b
      obtain ⟨⟨α, b₀⟩, rfl⟩ := (sigmaObjEquiv B (op ⦋0⦌)).symm.surjective b
      rw [sigmaObjEquiv_symm_mk]
      have hEq : (Limits.Sigma.map f).app (op ⦋0⦌) ((Sigma.ι B α).app (op ⦋0⦌) b₀) =
          (Sigma.ι C α).app (op ⦋0⦌) ((f α).app (op ⦋0⦌) b₀) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.Sigma.ι_map f α) (op ⦋0⦌)) b₀
      rw [hEq]
      exact (isKappaCompactObject_sigma_ι_iff C hCol α _).2 (hfComp α b₀)
    · intro x
      obtain ⟨⟨α, x₀⟩, rfl⟩ := (sigmaObjEquiv C (op ⦋0⦌)).symm.surjective x
      rw [sigmaObjEquiv_symm_mk]
      obtain ⟨K, hKs, hKf, d, c, hcd, hcCol, ⟨eIso⟩⟩ := hGen α x₀
      refine ⟨K, hKs, hKf, d ≫ Sigma.ι B α, c ≫ Sigma.ι C α, ?_,
        (isColimitDiagram_comp_sigma_ι_iff C hKf.nonempty_vertices α c).2 hcCol, ?_⟩
      · rw [← Category.assoc, hcd, Category.assoc, Category.assoc, Limits.Sigma.ι_map]
      · exact ⟨(SSet.mapHomotopyCategory (Sigma.ι C α)).mapIso eIso⟩

/-- **HTT Lemma 5.4.7.1.** Let `{C_α}_{α ∈ A}` be a family of ∞-categories indexed by a `u`-small
set `A : Type u` (possibly empty), and let `∐ C` be their coproduct in `SSet.{max u v}`. Then
`∐ C` is accessible if and only if each `C α` is accessible.

In the reverse direction, the accessibility cardinals `κ_α` may vary arbitrarily across `α : A`;
they are raised to a common regular cardinal `τ = Order.succ (2 ^ max ℵ₀ (⨆ α, κ_α))` via HTT
Proposition 5.4.2.9 (`IsKappaAccessibleQuasicategory.of_hasSharpCardinalBound_general`). -/
theorem isAccessibleQuasicategory_sigmaObj_iff [∀ α : A, (C α).Quasicategory] :
    IsAccessibleQuasicategory.{u, max u v} (∐ C) ↔
      ∀ α : A, IsAccessibleQuasicategory.{u, max u v} (C α) := by
  constructor
  · rintro ⟨hLoc, κ, hκAcc⟩ α
    exact ⟨(isLocallySmallQuasicategory_sigmaObj_iff C).1 hLoc α, κ,
      (isKappaAccessibleQuasicategory_sigmaObj_iff C hκAcc.1.isRegular).1 hκAcc α⟩
  · intro h
    refine ⟨(isLocallySmallQuasicategory_sigmaObj_iff C).2 (fun α ↦ (h α).1), ?_⟩
    choose κ hκ using fun α ↦ (h α).2
    let μ : Cardinal.{u} := max Cardinal.aleph0 (⨆ α : A, κ α)
    let τ : Cardinal.{u} := Order.succ (2 ^ μ)
    have hμ₀ : Cardinal.aleph0 ≤ μ := le_max_left _ _
    have hτReg : τ.IsRegular := Cardinal.isRegular_succ (le_trans hμ₀ (Cardinal.cantor μ).le)
    refine ⟨τ, (isKappaAccessibleQuasicategory_sigmaObj_iff C hτReg).2 fun α ↦ ?_⟩
    have hκα : κ α ≤ μ := le_trans (le_ciSup Cardinal.bddAbove_of_small α) (le_max_right _ _)
    exact (hκ α).of_hasSharpCardinalBound_general (h α).1 hτReg
      (hasSharpCardinalBound_succ_two_pow hκα hμ₀)

/-- Empty-index specialization of HTT Lemma 5.4.7.1: an empty coproduct of quasicategories is
`κ`-accessible for every regular cardinal `κ` (in particular `ℵ₀`-accessible). -/
theorem isKappaAccessibleQuasicategory_empty {A : Type u} [IsEmpty A]
    (C : A → SSet.{max u v}) {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaAccessibleQuasicategory.{max u v, u, u} (∐ C) κ := by
  let : ∀ α : A, (C α).Quasicategory := fun α ↦ IsEmpty.elim ‹IsEmpty A› α
  exact (isKappaAccessibleQuasicategory_sigmaObj_iff C hκ).2 (fun α ↦ IsEmpty.elim ‹IsEmpty A› α)

/-- Empty-index specialization of HTT Lemma 5.4.7.1: an empty coproduct of quasicategories is
accessible. -/
theorem isAccessibleQuasicategory_empty {A : Type u} [IsEmpty A]
    (C : A → SSet.{max u v}) :
    IsAccessibleQuasicategory.{u, max u v} (∐ C) := by
  let : ∀ α : A, (C α).Quasicategory := fun α ↦ IsEmpty.elim ‹IsEmpty A› α
  exact (isAccessibleQuasicategory_sigmaObj_iff C).2 (fun α ↦ IsEmpty.elim ‹IsEmpty A› α)

end MainTheorems

/-! ### Section 6: HTT Definition 5.4.2.1 (`Ind_κ`-presentation form) and comparison -/

section Definition5421

open PointwiseKanExtension

/-- **HTT Definition 5.4.2.1** (`κ`-accessible, literal `Ind_κ`-presentation form).
Let `κ : Cardinal.{u}` be a regular cardinal. A quasicategory `C : SSet.{u + 1}` is
`κ`-accessible if there exists a `u`-small quasicategory `C₀ : SSet.{u}` and a categorical
equivalence `indObjects C₀ κ ⟶ C`. -/
@[expose] def IsIndKappaAccessible (C : SSet.{u + 1}) (κ : Cardinal.{u}) : Prop :=
  κ.IsRegular ∧
    ∃ (C₀ : SSet.{u}) (_ : C₀.Quasicategory) (e : (indObjects C₀ κ : SSet.{u + 1}) ⟶ C),
      SSet.categoricalEquivalences e

/-- **HTT Definition 5.4.2.1** (accessible, literal `Ind_κ`-presentation form): `C` is
`κ`-accessible for some `u`-small regular cardinal `κ`. -/
@[expose] def IsIndAccessible (C : SSet.{u + 1}) : Prop :=
  ∃ κ : Cardinal.{u}, IsIndKappaAccessible.{u} C κ

set_option backward.isDefEq.respectTransparency false in
/-- For every `u`-small quasicategory `C₀ : SSet.{u}` and regular cardinal `κ : Cardinal.{u}`,
`indObjects C₀ κ` satisfies the compact-generation form `IsKappaAccessibleQuasicategory`. -/
theorem isKappaAccessibleQuasicategory_indObjects (C₀ : SSet.{u}) [C₀.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaAccessibleQuasicategory.{u + 1, u, u} (indObjects C₀ κ : SSet.{u + 1}) κ := by
  let U := (SSet.uliftFunctor.{u + 1, u}).obj C₀
  have hUq : U.Quasicategory := (quasicategory_ulift_iff C₀).2 inferInstance
  have hUs : FunctorToTypes.Small.{u} U := fun d ↦
    small_of_injective ULift.down_injective
  refine ⟨hasSmallKappaFilteredColimits_indObjects C₀ hκ,
    U, hUq, hUs, printedIndYoneda C₀ hκ, printedIndYoneda_isFullyFaithful C₀ hκ,
    fun b ↦ ?_, fun X ↦ ?_⟩
  · rcases b with ⟨b⟩
    exact isKappaCompactObject_printedIndYonedaVertex hκ b
  · let K := printedYonedaDensityIndex C₀ X.val
    have hKs : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall C₀ X.val
    have hKf : IsKappaFiltered K κ :=
      (isKappaFiltered_printedYonedaDensityIndex_iff_indKanExtension X.val).2
        ((mem_indObjects_obj_zero C₀ κ X.val).1 X.property)
    let d : K ⟶ U := linkProjection (printedYonedaEmbedding C₀) (SSet.const X.val)
    let c : simplicialRightCone K ⟶ (indObjects C₀ κ : SSet.{u + 1}) :=
      indYonedaDensityCone C₀ κ hκ X
    have hc_ι : c ≫ (indObjects C₀ κ).ι = printedYonedaDensityCone C₀ X.val :=
      indYonedaDensityCone_ι C₀ κ hκ X
    have hcd : simplicialRightConeDiagram.app K ≫ c = d ≫ printedIndYoneda C₀ hκ := by
      apply (cancel_mono (indObjects C₀ κ).ι).1
      rw [Category.assoc, hc_ι, Category.assoc, printedIndYoneda_ι]
      exact printedYonedaDensityCone_diagram C₀ X.val
    have hcCol : IsColimitDiagram c := isColimitDiagram_indYonedaDensityCone C₀ κ hκ X
    have hApexEq : c.app (op ⦋0⦌) (simplicialRightConeVertex K) = X := by
      apply Subtype.ext
      have h1 : (c ≫ (indObjects C₀ κ).ι).app (op ⦋0⦌) (simplicialRightConeVertex K) =
          (printedYonedaDensityCone C₀ X.val).app (op ⦋0⦌) (simplicialRightConeVertex K) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hc_ι (op ⦋0⦌)) _
      have h2 : (printedYonedaDensityCone C₀ X.val).app (op ⦋0⦌) (simplicialRightConeVertex K) =
          X.val := by
        have := congrArg SSet.yonedaEquiv (printedYonedaDensityCone_apex C₀ X.val)
        rw [SSet.yonedaEquiv_const] at this
        exact this
      exact h1.trans h2
    exact ⟨K, hKs, hKf, d, c, hcd, hcCol, ⟨eqToIso (congrArg SSet.HomotopyCategory.mk hApexEq)⟩⟩

/-- **HTT Proposition 5.4.2.2 (1)⇒(3)**: every `κ`-accessible quasicategory in the literal
`Ind_κ`-presentation sense of Definition 5.4.2.1 satisfies `IsKappaAccessibleQuasicategory`. -/
theorem IsIndKappaAccessible.isKappaAccessibleQuasicategory {C : SSet.{u + 1}} [C.Quasicategory]
    {κ : Cardinal.{u}} (h : IsIndKappaAccessible.{u} C κ) :
    IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ := by
  obtain ⟨hκ, C₀, hC₀q, e, he⟩ := h
  let : C₀.Quasicategory := hC₀q
  exact isKappaAccessibleQuasicategory_of_categoricalEquivalences he
    (isKappaAccessibleQuasicategory_indObjects C₀ hκ)

/-- Every accessible quasicategory in the literal `Ind_κ`-presentation sense of Definition 5.4.2.1
is accessible in the Book's canonical sense (`IsAccessibleQuasicategory`), including local
`u`-smallness. -/
theorem IsIndAccessible.isAccessibleQuasicategory {C : SSet.{u + 1}} [C.Quasicategory]
    (h : IsIndAccessible.{u} C) :
    IsAccessibleQuasicategory.{u, u + 1} C := by
  obtain ⟨κ, hκ⟩ := h
  have hAcc := hκ.isKappaAccessibleQuasicategory
  exact ⟨locallySmall_of_isKappaAccessible hAcc, κ, hAcc⟩

end Definition5421

end

end HigherToposTheory
