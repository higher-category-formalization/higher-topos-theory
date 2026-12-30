module

import HigherToposTheory.Chapter7.GerbeCohomologyClassification
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms
import Mathlib.Data.ZMod.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Examples and negative controls for HTT Remark 7.2.2.23, Lemma 7.2.2.25 & Theorem 7.2.2.26

1. **Positive `∞`-topos witnesses & negative control on `spaces.{0}` (HTT Remark 7.2.2.23 &
   Theorem 7.2.2.26(1)–(2))**:
   - Relative `n`-gerbe arrows in `spaces.{0}` are pullback-stable, target evaluation on the full
     subcategory of relative `n`-gerbes is a Cartesian fibration whose Cartesian edges are the
     pullback squares, and restricting to pullback squares yields the right fibration
     `unbandedGerbesTarget : Gerb_n(spaces.{0}) ⟶ spaces.{0}` for every `n : ℕ` (HTT Remark
     7.2.2.23).
   - Positive vertex & negative control: the identity arrow on `Δ[0]` in `spaces.{0}` is a relative
     `n`-gerbe (equivalently an `n`-gerbe in the slice `spaces.{0}_{/Δ[0]}` via
     `isRelativeNGerbe_iff_isGerbe_overcategoryVertex`), whereas the non-surjective inclusion
     `Δ[0] ⟶ nerve (Discrete Bool)` is NOT a relative `n`-gerbe for any `n : ℕ`.
   - Every `(n + 1)`-Eilenberg–MacLane object `u : 1 ⟶ K` in `spaces.{0}` is a relative
     `n`-gerbe (both `n`-connective and `n`-truncated).
   - Pulling back `Gerb_n(spaces.{0})` along a non-trivial fibration in groupoids (`Bool → PUnit`,
     a 2-sheeted covering / groupoid fibration) yields a right fibration `θ : Gerb^A_n → spaces.{0}`
     (HTT Theorem 7.2.2.26(1)).
2. **Moving Kan-fibration fiberwise equivalence with proper component summand (Lemma 7.2.2.25 &
   Hub #3662)**:
   - Let `IndiscreteBool` be the indiscrete groupoid on `Bool` (two distinct objects `false ≠ true`
     with a unique isomorphism between any two objects), so `B'' := nerve IndiscreteBool` is a
     non-point contractible Kan complex and `q : B'' ⟶ Δ[0]` is a non-identity trivial Kan
     fibration.
   - Let `D₂ := nerve (Discrete Bool)` (the two-point discrete Kan complex), `Z' := D₂ ⊗ B''`,
     `ψ' := snd D₂ B'' : Z' ⟶ B''` (a Kan fibration with two-point discrete fibers), and
     `θ' : Z' ⟶ Δ[0]` over `q : B'' ⟶ Δ[0]` and `𝟙 Δ[0] : Δ[0] ⟶ Δ[0]`.
   - Let `Z'' ⊊ Z'` be the proper component summand (`IsComponentSummand Z''`) selecting only the
     `true` component of `D₂`. Then:
     - `Z''.ι ≫ θ' : Z'' ⟶ Δ[0]` is a weak homotopy equivalence by
       `simplicialGeometricWeakEquivalences_of_componentSummand_fiberwise` and admits a simplicial
       homotopy inverse by `hasSimplicialHomotopyInverse_of_kanFibration_over_trivialKanFibration`.
     - **Negative control**: on the unrestricted ambient space `Z'`, `θ' : Z' ⟶ Δ[0]` does NOT
       have a simplicial homotopy inverse (`¬ HasSimplicialHomotopyInverse θ'`), demonstrating
       directly why restricting to the component summand `Z'' ⊊ Z'` is essential.
3. **Negative control — Hub #3662 `3 / 2 / 1` component separation on `A = ZMod 3`** (adapted
   from `Yonoha`,
   `https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3662#issuecomment-7981120456`):
   - Distinguishes all additive endomorphisms (`3`: ambient arrow space `Z'`), bijective
     endomorphisms (`2`: unbanded `Gerb_2`), and the identity automorphism (`1`: identity-band
     `Gerb_2^A`), showing why restricting to the identity-band component summand is essential.
-/

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse kanComplex_standardPoint kanFibration_pullback_snd)
open HigherToposTheory HigherToposTheory.GerbeCohomologyClassification
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.GerbeCohomologyClassification

noncomputable section

/-! ### 1. Positive `∞`-topos witnesses on `spaces.{0}` -/

/-- `spaces.{0}` carries the unbanded relative `n`-gerbe right fibration `Gerb_n(spaces.{0}) → spaces.{0}`
and every `(n + 1)`-Eilenberg–MacLane object in `spaces.{0}` is a relative `n`-gerbe. -/
example (n : ℕ) :
    IsPullbackStableArrowClass (relativeNGerbeArrows spaces.{0} n) ∧
      IsRightFibration (unbandedGerbesTarget spaces.{0} n) ∧
      (∀ {t K : spaces.{0} _⦋0⦌} (u : Edge t K),
        IsEilenbergMacLaneObject (n + 1)
          (LeanFormalizations.Quasicategories.arrowVertexOfEdge u) →
        IsRelativeNGerbe n (SSet.yonedaEquiv.symm u.edge)) := by
  have hS : IsInfinityTopos.{0, 1} spaces.{0} := isInfinityTopos_spaces.{0}
  exact ⟨isPullbackStableArrowClass_relativeNGerbeArrows hS n,
    isRightFibration_unbandedGerbesTarget hS n,
    fun u hu ↦ isRelativeNGerbe_of_isEilenbergMacLaneObject hS n u hu⟩

/-- A non-trivial fibration in groupoids: the projection from the discrete two-object groupoid
`Discrete (ULift.{1} Bool)` to the one-object groupoid `Discrete (ULift.{1} PUnit)`. -/
private def twoSheetFunctor :
    Discrete (ULift.{1, 0} Bool) ⥤ Discrete (ULift.{1, 0} PUnit.{1}) :=
  Discrete.functor (fun _ ↦ Discrete.mk ⟨PUnit.unit⟩)

private theorem fiberedInGroupoids_twoSheetFunctor : FiberedInGroupoids twoSheetFunctor := by
  refine ⟨?_, ?_⟩
  · intro x y f
    have hy : y = op (Discrete.mk ⟨PUnit.unit⟩) := by
      cases y with
      | op y' =>
        cases y' with
        | mk u => cases u with | up u' => cases u'; rfl
    refine ⟨x, 𝟙 x, hy.symm, ?_⟩
    subsingleton
  · intro x y f z
    have hxy : x = y := by
      cases x with
      | op x' =>
        cases y with
        | op y' =>
          cases x'; cases y'
          congr 2
          exact (Discrete.eq_of_hom f.unop).symm
    subst hxy
    refine ⟨?_, ?_⟩
    · intro a b hab
      exact Subsingleton.elim _ _
    · rintro ⟨⟨g₁, g₂⟩, h⟩
      refine ⟨g₁, Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))⟩

/-- Theorem 7.2.2.26(1) witness: pulling back `Gerb_n(spaces.{0})` along a non-trivial 2-sheeted
fibration in groupoids produces a right fibration over `spaces.{0}`. -/
example (n : ℕ) :
    IsRightFibration (bandedGerbesTarget (X := spaces.{0}) n
      (stdSimplex.isTerminalObj₀.from _ ≫
        SSet.const (ComposableArrows.mk₀ (Discrete.mk (ULift.up PUnit.unit))))
      twoSheetFunctor) :=
  isRightFibration_bandedGerbesTarget (isInfinityTopos_spaces.{0}) n _ twoSheetFunctor
    fiberedInGroupoids_twoSheetFunctor

/-! ### 2. Moving Kan-fibration fiberwise equivalence & proper component summand (Lemma 7.2.2.25) -/

section MovingComponentSummand

/-- The indiscrete groupoid on `Bool`: two distinct objects `false ≠ true` with a unique morphism
between any two objects. -/
private structure IndiscreteBool : Type 0 where
  val : Bool

private instance : SmallCategory IndiscreteBool where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

private abbrev baseB'' : SSet.{0} := nerve IndiscreteBool
private abbrev baseB : SSet.{0} := Δ[0]
private abbrev discTwo : SSet.{0} := nerve (Discrete Bool)
private abbrev totalZ' : SSet.{0} := discTwo ⊗ baseB''

private abbrev baseQ : baseB'' ⟶ baseB := stdSimplex.isTerminalObj₀.from baseB''
private abbrev projPsi' : totalZ' ⟶ baseB'' := snd discTwo baseB''
private abbrev mapTheta' : totalZ' ⟶ baseB := stdSimplex.isTerminalObj₀.from totalZ'

/-- A `ComposableArrows IndiscreteBool n` is completely determined by its `n + 1` object values. -/
private def indiscreteArrowsOfFun {n : ℕ} (f : Fin (n + 1) → Bool) :
    ComposableArrows IndiscreteBool n where
  obj i := ⟨f i⟩
  map _ := PUnit.unit

private theorem indiscreteArrows_ext {n : ℕ} {a b : ComposableArrows IndiscreteBool n}
    (h : ∀ i : Fin (n + 1), (a.obj i).val = (b.obj i).val) : a = b := by
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ rfl)
  cases ha : a.obj i; cases hb : b.obj i
  have hi := h i; rw [ha, hb] at hi
  exact congrArg IndiscreteBool.mk hi

/-- `q : nerve IndiscreteBool ⟶ Δ[0]` is a non-identity trivial Kan fibration. -/
private theorem trivialKanFibrations_baseQ : trivialKanFibrations baseQ := by
  rw [show trivialKanFibrations.{0} = (MorphismProperty.monomorphisms SSet.{0}).rlp from
    SSet.rlp_monomorphisms.symm]
  intro A B i hi
  have : Mono i := hi
  classical
  refine ⟨fun {f g} sq ↦ ?_⟩
  let vfun (b : B _⦋0⦌) : Bool :=
    if h : ∃ a : A _⦋0⦌, i.app (op ⦋0⦌) a = b then
      ((f.app (op ⦋0⦌) h.choose).obj 0).val
    else
      false
  let liftMap : B ⟶ baseB'' :=
    { app := fun ⟨⟨n⟩⟩ ↦ TypeCat.ofHom fun σ ↦
        indiscreteArrowsOfFun fun k ↦ vfun (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op σ)
      naturality := fun {d₁ d₂} θ ↦ by
        rcases d₁ with ⟨⟨n₁⟩⟩; rcases d₂ with ⟨⟨n₂⟩⟩
        ext σ
        apply indiscreteArrows_ext
        intro k
        change vfun (B.map (SimplexCategory.const ⦋0⦌ ⦋n₂⦌ k).op (B.map θ σ)) =
          vfun (B.map (SimplexCategory.const ⦋0⦌ ⦋n₁⦌ (θ.unop.toOrderHom k)).op σ)
        have hconst : (SimplexCategory.const ⦋0⦌ ⦋n₂⦌ k) ≫ θ.unop =
            SimplexCategory.const ⦋0⦌ ⦋n₁⦌ (θ.unop.toOrderHom k) := by
          ext j; rfl
        have hcomp := ConcreteCategory.congr_hom (B.map_comp θ (SimplexCategory.const ⦋0⦌ ⦋n₂⦌ k).op) σ
        dsimp only [types_comp_apply] at hcomp
        have hθ : θ = θ.unop.op := rfl
        rw [← hcomp, hθ, ← op_comp, hconst]
        rfl }
  have hfac : i ≫ liftMap = f := by
    ext d a
    rcases d with ⟨⟨n⟩⟩
    apply indiscreteArrows_ext
    intro k
    change vfun (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op (i.app (op ⦋n⦌) a)) =
      ((f.app (op ⦋n⦌) a).obj k).val
    have hnat_i := ConcreteCategory.congr_hom (i.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op) a
    dsimp only [types_comp_apply] at hnat_i
    rw [← hnat_i]
    have hex : ∃ a' : A _⦋0⦌, i.app (op ⦋0⦌) a' = i.app (op ⦋0⦌)
        (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op a) :=
      ⟨A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op a, rfl⟩
    dsimp only [vfun]
    rw [dite_eq_left hex]
    have hinj : Function.Injective (i.app (op ⦋0⦌)) := (mono_iff_injective _).1 inferInstance
    have heq : hex.choose = A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op a :=
      hinj hex.choose_spec
    rw [heq]
    have hnat_f := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op) a
    dsimp only [types_comp_apply] at hnat_f
    rw [hnat_f]
    rfl
  exact CommSq.HasLift.mk' ⟨liftMap, hfac, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- Every simplex of `nerve (Discrete Bool)` is constant on all its vertices. -/
private theorem discTwo_obj_eq {n : ℕ} (σ : discTwo _⦋n⦌) (k : Fin (n + 1)) :
    (σ.obj k).as = (σ.obj 0).as :=
  (Discrete.eq_of_hom (σ.map (homOfLE (Fin.zero_le k)))).symm

/-- `nerve (Discrete Bool) ⟶ Δ[0]` is a Kan fibration (every horn extends by its unique constant
value). -/
private theorem fibration_discTwo : Fibration (stdSimplex.isTerminalObj₀.from discTwo) := by
  rw [HomotopicalAlgebra.fibration_iff]
  intro A B g hg
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hg
  rcases hg with ⟨n, ⟨i⟩⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let v : Fin (n + 2) := i
  have hv_mem : (stdSimplex.obj₀Equiv.symm v : (Δ[n + 1] : SSet.{0}) _⦋0⦌) ∈
      (horn (n + 1) i).obj (op ⦋0⦌) := by
    rw [mem_horn_iff_notMem_range]
    let j : Fin (n + 2) := if i = 0 then ⟨1, by omega⟩ else 0
    have hji : j ≠ i := by
      dsimp only [j]
      split_ifs with h
      · subst h; intro h1; exact Nat.one_ne_zero (congrArg Fin.val h1)
      · exact Ne.symm h
    refine ⟨j, hji, ?_⟩
    rintro ⟨k, hk⟩
    exact hji hk.symm
  let c : Bool := ((a.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm v, hv_mem⟩).obj 0).as
  let constSimplex : (Δ[n + 1] : SSet.{0}) ⟶ discTwo :=
    SSet.const (ComposableArrows.mk₀ (Discrete.mk c))
  refine CommSq.HasLift.mk' ⟨constSimplex, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  ext d x k
  rcases d with ⟨⟨m⟩⟩
  have hval : ((a.app (op ⦋m⦌) x).obj k).as = c := by
      -- Every vertex of Λ[n+1, i] lies in a common 1-simplex with vertex v = i (the horn apex).
      let w : Fin (n + 2) := (stdSimplex.asOrderHom x.val) k
      have hw_edge_mem : (stdSimplex.objMk
          { toFun := fun t : Fin 2 ↦ if t = 0 then min w v else max w v
            monotone' := fun t₁ t₂ ht ↦ by
              fin_cases t₁ <;> fin_cases t₂
              · exact le_rfl
              · exact min_le_max
              · exact absurd ht (by decide)
              · exact le_rfl } :
          (Δ[n + 1] : SSet.{0}) _⦋1⦌) ∈ (horn (n + 1) i).obj (op ⦋1⦌) := by
        by_cases hwv : w = v
        · rw [mem_horn_iff_notMem_range]
          let j : Fin (n + 2) := if i = 0 then ⟨1, by omega⟩ else 0
          have hji : j ≠ i := by
            dsimp only [j]
            split_ifs with h
            · subst h; intro h1; exact Nat.one_ne_zero (congrArg Fin.val h1)
            · exact Ne.symm h
          refine ⟨j, hji, ?_⟩
          rintro ⟨t, ht⟩
          fin_cases t <;> simp [hwv, v] at ht <;> exact hji ht.symm
        · rw [mem_horn_iff_notMem_range]
          by_cases hlen : n = 0
          · -- For n = 0, Λ[1, i] only has vertices with image {i}, contradicting w ≠ v.
            exfalso
            obtain ⟨j, hji, hnot⟩ := (mem_horn_iff_notMem_range x.val i).1 x.prop
            have hwi : w ≠ j := fun h ↦ hnot ⟨k, h⟩
            have h1 : w.val ≠ i.val := fun e ↦ hwv (Fin.ext e)
            have h2 : j.val ≠ i.val := fun e ↦ hji (Fin.ext e)
            have h3 : w.val ≠ j.val := fun e ↦ hwi (Fin.ext e)
            have hwlt : w.val < 2 := by have := w.isLt; omega
            have hilt : i.val < 2 := by have := i.isLt; omega
            have hjlt : j.val < 2 := by have := j.isLt; omega
            omega
          · -- For n ≥ 1, there is a third index j ∈ Fin (n + 2) distinct from both w and v.
            have h3 : 3 ≤ n + 2 := by omega
            obtain ⟨j, hjw, hjv⟩ : ∃ j : Fin (n + 2), j ≠ w ∧ j ≠ v := by
              by_cases h0 : (0 : Fin (n + 2)) ≠ w ∧ (0 : Fin (n + 2)) ≠ v
              · exact ⟨0, h0⟩
              · by_cases h1 : (⟨1, by omega⟩ : Fin (n + 2)) ≠ w ∧ (⟨1, by omega⟩ : Fin (n + 2)) ≠ v
                · exact ⟨⟨1, by omega⟩, h1⟩
                · have h0_or : w = 0 ∨ v = 0 := by tauto
                  have h1_or : w = ⟨1, by omega⟩ ∨ v = ⟨1, by omega⟩ := by tauto
                  refine ⟨⟨2, by omega⟩, ?_, ?_⟩
                  · intro h2
                    have hw2 : w.val = 2 := congrArg Fin.val h2.symm
                    rcases h0_or with hw0 | hv0
                    · have : w.val = 0 := congrArg Fin.val hw0; omega
                    · rcases h1_or with hw1 | hv1
                      · have : w.val = 1 := congrArg Fin.val hw1; omega
                      · have h0v : v.val = 0 := congrArg Fin.val hv0
                        have h1v : v.val = 1 := congrArg Fin.val hv1
                        omega
                  · intro h2
                    have hv2 : v.val = 2 := congrArg Fin.val h2.symm
                    rcases h0_or with hw0 | hv0
                    · rcases h1_or with hw1 | hv1
                      · have h0w : w.val = 0 := congrArg Fin.val hw0
                        have h1w : w.val = 1 := congrArg Fin.val hw1
                        omega
                      · have : v.val = 1 := congrArg Fin.val hv1; omega
                    · have : v.val = 0 := congrArg Fin.val hv0; omega
            refine ⟨j, hjv, ?_⟩
            rintro ⟨t, ht⟩
            fin_cases t <;> simp at ht
            · rcases min_choice w v with hmin | hmin <;> rw [hmin] at ht
              · exact hjw ht.symm
              · exact hjv ht.symm
            · rcases max_choice w v with hmax | hmax <;> rw [hmax] at ht
              · exact hjw ht.symm
              · exact hjv ht.symm
      let e : (horn (n + 1) i : SSet.{0}) _⦋1⦌ := ⟨_, hw_edge_mem⟩
      have he_eq : ((a.app (op ⦋1⦌) e).obj 0).as = ((a.app (op ⦋1⦌) e).obj 1).as :=
        (discTwo_obj_eq (a.app (op ⦋1⦌) e) 1).symm
      have he0 : ((a.app (op ⦋1⦌) e).obj 0).as =
          ((a.app (op ⦋0⦌) ((horn (n + 1) i : SSet.{0}).map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e)).obj 0).as := by
        have hnat := ConcreteCategory.congr_hom (a.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) e
        dsimp only [types_comp_apply] at hnat
        rw [hnat]; rfl
      have he1 : ((a.app (op ⦋1⦌) e).obj 1).as =
          ((a.app (op ⦋0⦌) ((horn (n + 1) i : SSet.{0}).map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e)).obj 0).as := by
        have hnat := ConcreteCategory.congr_hom (a.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) e
        dsimp only [types_comp_apply] at hnat
        rw [hnat]; rfl
      have hxk : ((a.app (op ⦋m⦌) x).obj k).as =
          ((a.app (op ⦋0⦌) ((horn (n + 1) i : SSet.{0}).map
            (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op x)).obj 0).as := by
        have hnat := ConcreteCategory.congr_hom (a.naturality (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op) x
        dsimp only [types_comp_apply] at hnat
        rw [hnat]; rfl
      rw [hxk]
      by_cases hle : w ≤ v
      · have hpt0 : (horn (n + 1) i : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e =
            (horn (n + 1) i : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op x := by
          apply Subtype.ext; apply stdSimplex.ext; intro j
          change min w v = w; exact min_eq_left hle
        have hpt1 : (horn (n + 1) i : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e =
            ⟨stdSimplex.obj₀Equiv.symm v, hv_mem⟩ := by
          apply Subtype.ext; apply stdSimplex.ext; intro j
          change max w v = v; exact max_eq_right hle
        rw [← hpt0, ← he0, he_eq, he1, hpt1]
      · have hge : v ≤ w := le_of_not_ge hle
        have hpt0 : (horn (n + 1) i : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e =
            ⟨stdSimplex.obj₀Equiv.symm v, hv_mem⟩ := by
          apply Subtype.ext; apply stdSimplex.ext; intro j
          change min w v = v; exact min_eq_right hge
        have hpt1 : (horn (n + 1) i : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e =
            (horn (n + 1) i : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op x := by
          apply Subtype.ext; apply stdSimplex.ext; intro j
          change max w v = w; exact max_eq_left hge
        rw [← hpt1, ← he1, ← he_eq, he0, hpt0]
  exact hval.symm

private instance : Fibration projPsi' := by
  have hpb : IsPullback (fst discTwo baseB'') projPsi'
      (stdSimplex.isTerminalObj₀.from discTwo) baseQ := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (fst discTwo baseB'') projPsi' (stdSimplex.isTerminalObj₀.hom_ext _ _))
      fun s ↦ ?_)
    refine ⟨lift s.fst s.snd, CartesianMonoidalCategory.lift_fst _ _,
      CartesianMonoidalCategory.lift_snd _ _, fun hm1 hm2 ↦ ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · exact hm1.trans (CartesianMonoidalCategory.lift_fst _ _).symm
    · exact hm2.trans (CartesianMonoidalCategory.lift_snd _ _).symm
  rw [HomotopicalAlgebra.fibration_iff]
  have hf : SSet.modelCategoryQuillen.J.rlp (stdSimplex.isTerminalObj₀.from discTwo) :=
    (HomotopicalAlgebra.fibration_iff _).1 fibration_discTwo
  exact SSet.modelCategoryQuillen.J.rlp.of_isPullback hpb hf

/-- The proper component summand `Z'' ⊊ Z'` selecting the `true` component of `D₂`. -/
private def trueSummand : totalZ'.Subcomplex where
  obj _ := {x | (x.1.obj 0).as = true}
  map θ x hx := by
    change ((discTwo.map θ x.1).obj 0).as = true
    have h0 := discTwo_obj_eq x.1 (θ.unop.toOrderHom 0)
    exact h0.trans hx

private theorem isComponentSummand_trueSummand : IsComponentSummand trueSummand := by
  refine ⟨fun {n} σ v hv ↦ ?_⟩
  change (σ.1.obj 0).as = true
  have hv' : (σ.1.obj v).as = true := hv
  exact (discTwo_obj_eq σ.1 v).symm.trans hv'

/-- `trueSummand` is a *proper* subcomplex of `totalZ'` (it omits `(false, false)`). -/
private theorem trueSummand_proper :
    ((ComposableArrows.mk₀ (Discrete.mk false),
      ComposableArrows.mk₀ (IndiscreteBool.mk false)) : totalZ' _⦋0⦌) ∉
      trueSummand.obj (op ⦋0⦌) := by
  change false = true → False
  decide

/-- **Lemma 7.2.2.25 & Hub #3662 positive witness**: restricting the non-equivalence
`θ' : Z' ⟶ Δ[0]` to the proper component summand `Z'' ⊊ Z'` yields both a weak homotopy
equivalence (`simplicialGeometricWeakEquivalences_of_componentSummand_fiberwise`) and a simplicial
homotopy equivalence (`hasSimplicialHomotopyInverse_of_kanFibration_over_trivialKanFibration`) over
the non-identity trivial Kan fibration `q : nerve IndiscreteBool ⟶ Δ[0]`. -/
example :
    simplicialGeometricWeakEquivalences (trueSummand.ι ≫ mapTheta') ∧
      HasSimplicialHomotopyInverse (trueSummand.ι ≫ mapTheta') := by
  have : baseB.KanComplex := kanComplex_standardPoint
  have : Fibration (𝟙 baseB) := by
    rw [HomotopicalAlgebra.fibration_iff]
    exact MorphismProperty.of_isIso _ _
  have : Fibration baseQ := by
    rw [HomotopicalAlgebra.fibration_iff]
    exact MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms baseQ
      (show (MorphismProperty.monomorphisms SSet.{0}).rlp baseQ from
        SSet.rlp_monomorphisms.symm ▸ trivialKanFibrations_baseQ)
  have : baseB''.KanComplex := isFibrant_of_fibration baseQ
  have hfib : ∀ b : (Δ[0] : SSet.{0}) ⟶ baseB'',
      HasSimplicialHomotopyInverse
        (pullback.lift (pullback.fst (trueSummand.ι ≫ projPsi') b ≫ (trueSummand.ι ≫ mapTheta'))
          (pullback.snd (trueSummand.ι ≫ projPsi') b)
          (stdSimplex.isTerminalObj₀.hom_ext _ _) :
          pullback (trueSummand.ι ≫ projPsi') b ⟶ pullback (𝟙 baseB) (b ≫ baseQ)) := by
    intro b
    let f : pullback (trueSummand.ι ≫ projPsi') b ⟶ pullback (𝟙 baseB) (b ≫ baseQ) :=
      pullback.lift (pullback.fst (trueSummand.ι ≫ projPsi') b ≫ (trueSummand.ι ≫ mapTheta'))
        (pullback.snd (trueSummand.ι ≫ projPsi') b) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    let sec : (Δ[0] : SSet.{0}) ⟶ trueSummand :=
      Subcomplex.lift (lift (SSet.const (ComposableArrows.mk₀ (Discrete.mk true))) b) (by
        rintro ⟨⟨m⟩⟩ _ ⟨y, rfl⟩; rfl)
    let g : pullback (𝟙 baseB) (b ≫ baseQ) ⟶ pullback (trueSummand.ι ≫ projPsi') b :=
      pullback.lift (pullback.snd (𝟙 baseB) (b ≫ baseQ) ≫ sec)
        (pullback.snd (𝟙 baseB) (b ≫ baseQ)) (by
          rw [Category.assoc, ← Category.assoc sec, Subcomplex.lift_ι,
            CartesianMonoidalCategory.lift_snd])
    have hfg : f ≫ g = 𝟙 _ := by
      apply pullback.hom_ext
      · apply (cancel_mono trueSummand.ι).1
        apply CartesianMonoidalCategory.hom_ext
        · simp only [f, g, sec, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
            Subcomplex.lift_ι_assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
          ext d x k
          rcases d with ⟨⟨m⟩⟩
          have hmem := ((pullback.fst (trueSummand.ι ≫ projPsi') b).app (op ⦋m⦌) x).property
          have h0 : ((((pullback.fst (trueSummand.ι ≫ projPsi') b).app (op ⦋m⦌) x).val.1).obj 0).as =
              true := hmem
          have hk := discTwo_obj_eq ((pullback.fst (trueSummand.ι ≫ projPsi') b).app (op ⦋m⦌) x).val.1 k
          exact (hk.trans h0).symm
        · simp only [f, g, sec, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc,
            Subcomplex.lift_ι_assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]
          exact pullback.condition.symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hgf : g ≫ f = 𝟙 _ := by
      apply pullback.hom_ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _
    exact ⟨g, ⟨hfg ▸ SSet.RelativeMorphism.Homotopy.refl _⟩,
      ⟨hgf ▸ SSet.RelativeMorphism.Homotopy.refl _⟩⟩
  have : Fibration (trueSummand.ι ≫ projPsi') :=
    fibration_componentSummand projPsi' trueSummand isComponentSummand_trueSummand
  refine ⟨simplicialGeometricWeakEquivalences_of_componentSummand_fiberwise
      mapTheta' projPsi' (𝟙 baseB) baseQ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      trivialKanFibrations_baseQ trueSummand isComponentSummand_trueSummand hfib,
    hasSimplicialHomotopyInverse_of_kanFibration_over_trivialKanFibration
      (trueSummand.ι ≫ mapTheta') (trueSummand.ι ≫ projPsi') (𝟙 baseB) baseQ
      (stdSimplex.isTerminalObj₀.hom_ext _ _) trivialKanFibrations_baseQ hfib⟩

/-- **Negative control on the unrestricted ambient space `Z'`**: `θ' : Z' ⟶ Δ[0]` has NO
simplicial homotopy inverse (since `Z' = D₂ ⊗ B''` has two distinct connected components `false`
and `true` while `Δ[0]` is connected). -/
theorem not_hasSimplicialHomotopyInverse_mapTheta' :
    ¬ HasSimplicialHomotopyInverse mapTheta' := by
  rintro ⟨g, hleft, _⟩
  let vF : totalZ' _⦋0⦌ :=
    (ComposableArrows.mk₀ (Discrete.mk false), ComposableArrows.mk₀ (IndiscreteBool.mk false))
  let vT : totalZ' _⦋0⦌ :=
    (ComposableArrows.mk₀ (Discrete.mk true), ComposableArrows.mk₀ (IndiscreteBool.mk false))
  have hcomp_eq : ∀ {f₁ f₂ : totalZ' ⟶ totalZ'},
      SSet.Homotopy f₁ f₂ → ∀ x : totalZ' _⦋0⦌,
        ((f₁.app (op ⦋0⦌) x).1.obj 0).as = ((f₂.app (op ⦋0⦌) x).1.obj 0).as := by
    intro f₁ f₂ H x
    let e : (totalZ' ⊗ Δ[1] : SSet.{0}) _⦋1⦌ :=
      (totalZ'.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    have h0 := ConcreteCategory.congr_hom (congr_app H.h₀ (op ⦋0⦌)) x
    have h1 := ConcreteCategory.congr_hom (congr_app H.h₁ (op ⦋0⦌)) x
    have hconst := discTwo_obj_eq (H.h.app (op ⦋1⦌) e).1 1
    have hd1 := ConcreteCategory.congr_hom (H.h.naturality (SimplexCategory.δ (1 : Fin 2)).op) e
    have hd0 := ConcreteCategory.congr_hom (H.h.naturality (SimplexCategory.δ (0 : Fin 2)).op) e
    dsimp only [types_comp_apply] at hd0 hd1 h0 h1
    have he1 : ((totalZ' ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.δ (1 : Fin 2)).op e) =
        (SSet.ι₀.app (op ⦋0⦌) x) := by
      refine Prod.ext ?_ ?_
      · change totalZ'.map (SimplexCategory.δ (1 : Fin 2)).op
          (totalZ'.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) = x
        have := ConcreteCategory.congr_hom (totalZ'.map_comp
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (SimplexCategory.δ (1 : Fin 2)).op) x
        dsimp only [types_comp_apply] at this
        rw [← this, ← op_comp]
        have hid : SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
          ext j; fin_cases j; rfl
        rw [hid, op_id, totalZ'.map_id]; rfl
      · apply stdSimplex.ext; intro j; fin_cases j; rfl
    have he0 : ((totalZ' ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.δ (0 : Fin 2)).op e) =
        (SSet.ι₁.app (op ⦋0⦌) x) := by
      refine Prod.ext ?_ ?_
      · change totalZ'.map (SimplexCategory.δ (0 : Fin 2)).op
          (totalZ'.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) = x
        have := ConcreteCategory.congr_hom (totalZ'.map_comp
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (SimplexCategory.δ (0 : Fin 2)).op) x
        dsimp only [types_comp_apply] at this
        rw [← this, ← op_comp]
        have hid : SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
          ext j; fin_cases j; rfl
        rw [hid, op_id, totalZ'.map_id]; rfl
      · apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [he1] at hd1; rw [he0] at hd0
    have hl : ((f₁.app (op ⦋0⦌) x).1.obj 0).as = ((H.h.app (op ⦋1⦌) e).1.obj 0).as := by
      rw [← h0]
      change ((H.h.app (op ⦋0⦌) (SSet.ι₀.app (op ⦋0⦌) x)).1.obj 0).as = _
      rw [hd1]; rfl
    have hr : ((f₂.app (op ⦋0⦌) x).1.obj 0).as = ((H.h.app (op ⦋1⦌) e).1.obj 1).as := by
      rw [← h1]
      change ((H.h.app (op ⦋0⦌) (SSet.ι₁.app (op ⦋0⦌) x)).1.obj 0).as = _
      rw [hd0]; rfl
    rw [hl, hr, hconst]
  have hF : ((g.app (op ⦋0⦌) (mapTheta'.app (op ⦋0⦌) vF)).1.obj 0).as = false :=
    hcomp_eq hleft.some vF
  have hT : ((g.app (op ⦋0⦌) (mapTheta'.app (op ⦋0⦌) vT)).1.obj 0).as = true :=
    hcomp_eq hleft.some vT
  have hpt : mapTheta'.app (op ⦋0⦌) vF = mapTheta'.app (op ⦋0⦌) vT := by
    apply stdSimplex.ext; intro j; fin_cases j; rfl
  rw [hpt, hT] at hF
  exact Bool.noConfusion hF

/-- **HTT Remark 7.2.2.23 positive witness and negative control on `spaces.{0}`**:
1. Target evaluation on relative `n`-gerbes is a Cartesian fibration whose Cartesian edges are the
   pullback squares, and restricting to pullback squares yields the right fibration
   `Gerb_n(spaces.{0}) ⟶ spaces.{0}`.
2. The identity arrow on `Δ[0]` in `spaces.{0}` is a relative `n`-gerbe (and an `n`-gerbe in the
   slice `spaces.{0}_{/Δ[0]}`), while the inclusion `false : Δ[0] ⟶ nerve (Discrete Bool)` is NOT
   a relative `n`-gerbe for any `n : ℕ` (showing `relativeNGerbeArrows spaces.{0} n` is a genuinely
   proper subclass of all arrows). -/
example (n : ℕ) :
    letI : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
    letI : Fibration (stdSimplex.isTerminalObj₀.from discTwo) := fibration_discTwo
    letI : discTwo.KanComplex := isFibrant_of_fibration (stdSimplex.isTerminalObj₀.from discTwo)
    IsCartesianFibration (arrowClassTarget (relativeNGerbeArrows spaces.{0} n)) ∧
      IsRightFibration (unbandedGerbesTarget spaces.{0} n) ∧
      LowDegreeNonabelianCohomologyDim.IsGerbe n
        (overcategoryVertex
          (Edge.mk' (SSet.yonedaEquiv
            (SSet.yonedaEquiv.symm
              (Edge.id (spaces.ofKan (KanCat.of (Δ[0] : SSet.{0})))).edge)))) ∧
      ¬ IsRelativeNGerbe n
        (SSet.yonedaEquiv.symm
          (spacesEdge (SSet.const (ComposableArrows.mk₀ (Discrete.mk false)) :
            (Δ[0] : SSet.{0}) ⟶ discTwo)).edge) := by
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  let : Fibration (stdSimplex.isTerminalObj₀.from discTwo) := fibration_discTwo
  let : discTwo.KanComplex := isFibrant_of_fibration (stdSimplex.isTerminalObj₀.from discTwo)
  have hS : IsInfinityTopos.{0, 1} spaces.{0} := isInfinityTopos_spaces.{0}
  have hid : IsRelativeNGerbe n
      (SSet.yonedaEquiv.symm
        (Edge.id (spaces.ofKan (KanCat.of (Δ[0] : SSet.{0})))).edge) := by
    have hedge :
        (Edge.mk' (SSet.yonedaEquiv
          (SSet.yonedaEquiv.symm
            (Edge.id (spaces.ofKan (KanCat.of (Δ[0] : SSet.{0})))).edge))).edge =
          (Edge.id (spaces.ofKan (KanCat.of (Δ[0] : SSet.{0})))).edge := by
      simp
    have hiso : IsIso (SSet.HomotopyCategory.homMk
        (Edge.mk' (SSet.yonedaEquiv
          (SSet.yonedaEquiv.symm
            (Edge.id (spaces.ofKan (KanCat.of (Δ[0] : SSet.{0})))).edge)))) := by
      refine isIso_homMk_of_edge_eq (Edge.id _) _ hedge.symm ?_
      rw [SSet.HomotopyCategory.homMk_id]
      infer_instance
    refine ⟨isNConnective_of_isIso _ hiso _, ?_⟩
    exact ((isTruncatedMorphism_neg_two_iff_isIso _).2 hiso).mono (by omega)
  have hnot : ¬ IsRelativeNGerbe n
      (SSet.yonedaEquiv.symm
        (spacesEdge (SSet.const (ComposableArrows.mk₀ (Discrete.mk false)) :
          (Δ[0] : SSet.{0}) ⟶ discTwo)).edge) := by
    intro h
    have h0 : IsNConnective (0 : WithBot (WithTop ℕ))
        (spacesEdge (SSet.const (ComposableArrows.mk₀ (Discrete.mk false)) :
          (Δ[0] : SSet.{0}) ⟶ discTwo)) := by
      have hconn0 : IsNConnective (0 : WithBot (WithTop ℕ))
          (Edge.mk' (SSet.yonedaEquiv
            (SSet.yonedaEquiv.symm
              (spacesEdge (SSet.const (ComposableArrows.mk₀ (Discrete.mk false)) :
                (Δ[0] : SSet.{0}) ⟶ discTwo)).edge))) :=
        h.1.mono (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (Nat.zero_le n)))
      exact (isNConnective_iff_of_edge_eq (by simp) _).1 hconn0
    have hsurj := (isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀ _).1
      ((isNConnective_zero_iff _).1 h0)
    obtain ⟨c, hc⟩ := hsurj (SSet.π₀.mk (ComposableArrows.mk₀ (Discrete.mk true)))
    induction c with
    | mk v =>
      have hLift : SSet.π₀.lift (X := discTwo) (fun x : discTwo _⦋0⦌ ↦ (x.obj 0).as)
          (fun a b e ↦ by
            have h0e : (e.edge.obj 0).as = (a.obj 0).as :=
              congrArg (fun z : discTwo _⦋0⦌ ↦ (z.obj 0).as) e.src_eq
            have h1e : (e.edge.obj 1).as = (b.obj 0).as :=
              congrArg (fun z : discTwo _⦋0⦌ ↦ (z.obj 0).as) e.tgt_eq
            exact h0e.symm.trans ((discTwo_obj_eq e.edge 1).symm.trans h1e))
          (SSet.π₀.mk (ComposableArrows.mk₀ (Discrete.mk false))) =
        SSet.π₀.lift (X := discTwo) (fun x : discTwo _⦋0⦌ ↦ (x.obj 0).as)
          (fun a b e ↦ by
            have h0e : (e.edge.obj 0).as = (a.obj 0).as :=
              congrArg (fun z : discTwo _⦋0⦌ ↦ (z.obj 0).as) e.src_eq
            have h1e : (e.edge.obj 1).as = (b.obj 0).as :=
              congrArg (fun z : discTwo _⦋0⦌ ↦ (z.obj 0).as) e.tgt_eq
            exact h0e.symm.trans ((discTwo_obj_eq e.edge 1).symm.trans h1e))
          (SSet.π₀.mk (ComposableArrows.mk₀ (Discrete.mk true))) :=
        congrArg _ hc
      exact Bool.false_ne_true hLift
  exact ⟨isCartesianFibration_relativeNGerbeFullTarget hS n,
    isRightFibration_unbandedGerbesTarget hS n,
    (isRelativeNGerbe_iff_isGerbe_overcategoryVertex hS n _).1 hid,
    hnot⟩

end MovingComponentSummand

/-! ### 3. Negative control: Hub #3662 `3 / 2 / 1` component separation on `A = ZMod 3` -/

section ZMod3Separation

abbrev BandGroup := ZMod 3

def scaleHom (a : BandGroup) : BandGroup →+ BandGroup where
  toFun b := a * b
  map_zero' := mul_zero a
  map_add' := mul_add a

theorem scaleHom_eval (f : BandGroup →+ BandGroup) : scaleHom (f 1) = f := by
  ext b
  have hb : b = 0 ∨ b = 1 ∨ b = 1 + 1 := by
    exact (by decide : ∀ x : BandGroup, x = 0 ∨ x = 1 ∨ x = 1 + 1) b
  rcases hb with rfl | rfl | rfl <;> simp [scaleHom, mul_add]

def endEquiv : (BandGroup →+ BandGroup) ≃ BandGroup where
  toFun f := f 1
  invFun := scaleHom
  left_inv := scaleHom_eval
  right_inv a := mul_one a

theorem bijective_scaleHom_iff (a : BandGroup) : Function.Bijective (scaleHom a) ↔ a ≠ 0 := by
  change Function.Bijective (fun x : BandGroup ↦ a * x) ↔ a ≠ 0
  revert a
  decide

theorem scaleHom_eq_id_iff (a : BandGroup) : scaleHom a = AddMonoidHom.id BandGroup ↔ a = 1 := by
  constructor
  · intro h
    simpa [scaleHom] using DFunLike.congr_fun h 1
  · rintro rfl
    ext x
    simp [scaleHom]

def autEquiv : {f : BandGroup →+ BandGroup // Function.Bijective f} ≃ {a : BandGroup // a ≠ 0} where
  toFun f := ⟨f.1 1, (bijective_scaleHom_iff _).1 (by rw [scaleHom_eval]; exact f.2)⟩
  invFun a := ⟨scaleHom a.1, (bijective_scaleHom_iff _).2 a.2⟩
  left_inv f := Subtype.ext (scaleHom_eval f.1)
  right_inv a := Subtype.ext (mul_one a.1)

def idBandEquiv : {f : BandGroup →+ BandGroup // f = AddMonoidHom.id BandGroup} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨AddMonoidHom.id BandGroup, rfl⟩
  left_inv f := Subtype.ext f.2.symm
  right_inv x := by cases x; rfl

/-- **Hub #3662 negative control**: on `A = ZMod 3`, the unrestricted endomorphism set (ambient
`Z'`), the bijective automorphism set (unbanded `Gerb_2`), and the identity-band set (`Gerb_2^A`)
have strictly different cardinalities `3`, `2`, and `1`. -/
theorem zmod3_three_two_one :
    Nat.card (BandGroup →+ BandGroup) = 3 ∧
      Nat.card {f : BandGroup →+ BandGroup // Function.Bijective f} = 2 ∧
      Nat.card {f : BandGroup →+ BandGroup // f = AddMonoidHom.id BandGroup} = 1 := by
  rw [Nat.card_congr endEquiv, Nat.card_congr autEquiv, Nat.card_congr idBandEquiv]
  simp only [Nat.card_eq_fintype_card]
  decide

end ZMod3Separation

end

end HigherToposTheory.Examples.GerbeCohomologyClassification
