module

public import HigherToposTheory.Chapter6.LocalModelStructure.LocalEquivalences
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Order.CompleteBooleanAlgebra

import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.SheafOfTypes

/-!
# Localic Boolean localization for arbitrary small Grothendieck sites

Constructs, without universe bumps and without assuming enough points, the localic Boolean
localization pipeline used to prove pushout stability of local equivalences (HTT Proposition
6.5.2.1):

1. **Path poset reduction** (`PathPoset C`, `pathEndpoint : PathPoset C ⥤ C`, `pathTopology J`):
   replaces an arbitrary small site `(C, J)` by a small poset site `(PathPoset C, pathTopology J)`
   such that precomposition with `pathEndpoint.op` preserves and reflects `IsLocalEquivalence`.
2. **Frame of `K`-closed downsets** (`ClosedDownset K`, `frameTopology L`, `toClosedDownset K`):
   exhibits `(P, K)` as a dense subsite of `(ClosedDownset K, frameTopology (ClosedDownset K))`,
   yielding `closedDownsetSheafEquiv K : Sheaf K (Type u) ≌ Sheaf (frameTopology (ClosedDownset K)) (Type u)`.
3. **Complete Boolean cover** (`BoolCover L`, `boolMapFunctor L : L ⥤ BoolCover L`):
   constructs a complete Boolean algebra `BoolCover L : Type u` and an order-reflecting frame
   homomorphism `boolMap : L → BoolCover L`, whose functor `boolMapFunctor L` is continuous and
   representably flat.
4. **Exact conservative Boolean localization** (`boolLoc K`, `boolLocSimplicial K`):
   a left-exact, colimit-preserving functor `(Pᵒᵖ ⥤ Type u) ⥤ Sheaf J_B (Type u)` that preserves
   and reflects local surjections, together with its degreewise simplicial extension.
-/

public section

open CategoryTheory CategoryTheory.Functor Limits Opposite SSet ConcreteCategory

universe u

namespace HigherToposTheory.LocalModelStructure

noncomputable section

/-! ### Section 1: Path poset reduction `(PathPoset C, pathTopology J)` -/

section PathPoset

variable {C : Type u} [SmallCategory C]

/-- Nonempty finite composable chains of morphisms in `C` ending at `c`. -/
inductive PathFrom (C : Type u) [SmallCategory C] : C → Type u where
  | nil (c : C) : PathFrom C c
  | cons {c d : C} (f : d ⟶ c) (p : PathFrom C c) : PathFrom C d

/-- The small poset of nonempty finite composable chains in `C`, ordered by right-extension. -/
abbrev PathPoset (C : Type u) [SmallCategory C] : Type u := Σ c : C, PathFrom C c

/-- Length (number of morphisms) of a path. -/
@[expose] def PathFrom.length : ∀ {c : C}, PathFrom C c → ℕ
  | _, .nil _ => 0
  | _, .cons _ p => p.length + 1

/-- Drop one leading morphism from a path (fixing length-0 paths). -/
@[expose] def PathPoset.tail (p : PathPoset C) : PathPoset C :=
  match p with
  | ⟨c, .nil _⟩ => ⟨c, .nil c⟩
  | ⟨_, .cons _ q⟩ => ⟨_, q⟩

/-- The leading morphism of a path (or identity for length-0 paths). -/
@[expose] def PathPoset.tailHom (p : PathPoset C) : p.1 ⟶ p.tail.1 :=
  match p with
  | ⟨c, .nil _⟩ => 𝟙 c
  | ⟨_, .cons f _⟩ => f

/-- Drop `k` leading morphisms from a path. -/
@[expose] def PathPoset.drop : ℕ → PathPoset C → PathPoset C
  | 0, p => p
  | k + 1, p => PathPoset.drop k p.tail

/-- Composite of the first `k` leading morphisms of a path. -/
@[expose] def PathPoset.dropHom : ∀ (k : ℕ) (p : PathPoset C), p.1 ⟶ (PathPoset.drop k p).1
  | 0, p => 𝟙 p.1
  | k + 1, p => p.tailHom ≫ PathPoset.dropHom k p.tail

/-- Extend a path `p` by prepending a morphism `g : d ⟶ p.1`. -/
@[expose] def PathPoset.extend (p : PathPoset C) {d : C} (g : d ⟶ p.1) : PathPoset C :=
  ⟨d, .cons g p.2⟩

theorem PathPoset.drop_add (a b : ℕ) (p : PathPoset C) :
    PathPoset.drop (a + b) p = PathPoset.drop b (PathPoset.drop a p) := by
  induction a generalizing p with
  | zero => simp [PathPoset.drop]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih p.tail

theorem PathPoset.dropHom_add_aux (a b c : ℕ) (hc : c = a + b) (p : PathPoset C)
    (heq : PathPoset.drop c p = PathPoset.drop b (PathPoset.drop a p)) :
    PathPoset.dropHom c p ≫ eqToHom (congrArg Sigma.fst heq) =
      PathPoset.dropHom a p ≫ PathPoset.dropHom b (PathPoset.drop a p) := by
  subst hc
  induction a generalizing p with
  | zero =>
    have h0 : 0 + b = b := Nat.zero_add b
    have hgen : ∀ (m : ℕ) (hm : m = b) (he : PathPoset.drop m p = PathPoset.drop b p),
        PathPoset.dropHom m p ≫ eqToHom (congrArg Sigma.fst he) =
          𝟙 p.1 ≫ PathPoset.dropHom b p := by
      rintro _ rfl _; simp
    exact hgen _ h0 heq
  | succ a ih =>
    have hsucc : (a + 1) + b = (a + b) + 1 := Nat.succ_add a b
    have hgen : ∀ (m : ℕ) (hm : m = (a + b) + 1)
        (he : PathPoset.drop m p = PathPoset.drop b (PathPoset.drop (a + 1) p)),
        PathPoset.dropHom m p ≫ eqToHom (congrArg Sigma.fst he) =
          (p.tailHom ≫ PathPoset.dropHom a p.tail) ≫
            PathPoset.dropHom b (PathPoset.drop a p.tail) := by
      rintro _ rfl he
      change (p.tailHom ≫ PathPoset.dropHom (a + b) p.tail) ≫ eqToHom (congrArg Sigma.fst he) = _
      have he' : PathPoset.drop (a + b) p.tail = PathPoset.drop b (PathPoset.drop a p.tail) := he
      exact (Category.assoc _ _ _).trans
        ((congrArg (p.tailHom ≫ ·) (ih p.tail he')).trans (Category.assoc _ _ _).symm)
    exact hgen _ hsucc heq

instance : PartialOrder (PathPoset C) where
  le p q := q.2.length ≤ p.2.length ∧ PathPoset.drop (p.2.length - q.2.length) p = q
  le_refl p := ⟨le_rfl, by simp [PathPoset.drop]⟩
  le_trans p q r hpq hqr := by
    refine ⟨hqr.1.trans hpq.1, ?_⟩
    have hsplit : p.2.length - r.2.length = (p.2.length - q.2.length) + (q.2.length - r.2.length) := by
      omega
    rw [hsplit, PathPoset.drop_add, hpq.2, hqr.2]
  le_antisymm p q hpq hqp := by
    have hlen : p.2.length = q.2.length := le_antisymm hqp.1 hpq.1
    have h := hpq.2
    rw [hlen, Nat.sub_self] at h
    exact h

theorem PathPoset.extend_le (p : PathPoset C) {d : C} (g : d ⟶ p.1) :
    p.extend g ≤ p := by
  refine ⟨Nat.le_succ _, ?_⟩
  change PathPoset.drop ((p.2.length + 1) - p.2.length) (p.extend g) = p
  rw [Nat.add_sub_cancel_left]
  rfl

/-- Endpoint projection functor `π : PathPoset C ⥤ C`. -/
@[expose] def pathEndpoint : PathPoset C ⥤ C where
  obj p := p.1
  map {p q} h :=
    PathPoset.dropHom (p.2.length - q.2.length) p ≫ eqToHom (congrArg Sigma.fst (leOfHom h).2)
  map_id p := by
    have h : p.2.length - p.2.length = 0 := Nat.sub_self _
    have h1 : ∀ (k : ℕ) (hk : k = 0) (heq : PathPoset.drop k p = p),
        PathPoset.dropHom k p ≫ eqToHom (congrArg Sigma.fst heq) = 𝟙 p.1 := by
      rintro _ rfl _
      change 𝟙 p.1 ≫ eqToHom rfl = 𝟙 p.1
      rw [eqToHom_refl, Category.comp_id]
    exact h1 _ h (leOfHom (𝟙 p)).2
  map_comp {p q r} f g := by
    have hpq := leOfHom f
    have hqr := leOfHom g
    have hsplit : p.2.length - r.2.length = (p.2.length - q.2.length) + (q.2.length - r.2.length) := by
      have h1 := hpq.1; have h2 := hqr.1; omega
    have hgen : ∀ (a b c : ℕ) (hc : c = a + b) (hq : PathPoset.drop a p = q)
        (hr : PathPoset.drop b q = r) (hpr : PathPoset.drop c p = r),
        PathPoset.dropHom c p ≫ eqToHom (congrArg Sigma.fst hpr) =
          (PathPoset.dropHom a p ≫ eqToHom (congrArg Sigma.fst hq)) ≫
            (PathPoset.dropHom b q ≫ eqToHom (congrArg Sigma.fst hr)) := by
      rintro a b c hc rfl rfl hpr
      simpa [Category.assoc] using PathPoset.dropHom_add_aux a b c hc p hpr
    exact hgen _ _ _ hsplit hpq.2 hqr.2 (leOfHom (f ≫ g)).2

theorem pathEndpoint_extend (p : PathPoset C) {d : C} (g : d ⟶ p.1) :
    pathEndpoint.map (homOfLE (p.extend_le g)) = g := by
  have h1 : ∀ (k : ℕ) (hk : k = 1) (heq : PathPoset.drop k (p.extend g) = p),
      PathPoset.dropHom k (p.extend g) ≫ eqToHom (congrArg Sigma.fst heq) = g := by
    rintro _ rfl _
    change (g ≫ 𝟙 p.1) ≫ eqToHom rfl = g
    rw [eqToHom_refl, Category.comp_id, Category.comp_id]
  exact h1 _ (Nat.add_sub_cancel_left p.2.length 1) (p.extend_le g).2

/-- The presieve in `C` at `q.1` consisting of images of arrows `r ≤ q` belonging to `S`. -/
@[expose] def pathImagePresieve {p : PathPoset C} (S : Sieve p) (q : PathPoset C) (hq : q ≤ p) :
    Presieve q.1 :=
  fun d (g : d ⟶ q.1) ↦ ∃ (r : PathPoset C) (hrq : r ≤ q),
    S (homOfLE (hrq.trans hq)) ∧
      ∃ (hd : r.1 = d), eqToHom hd.symm ≫ pathEndpoint.map (homOfLE hrq) = g

/-- The pulled-back Grothendieck topology on `PathPoset C` induced by `(C, J)`. -/
@[expose] def pathTopology (J : GrothendieckTopology C) : GrothendieckTopology (PathPoset C) where
  sieves p := {S : Sieve p | ∀ (q : PathPoset C) (hq : q ≤ p),
    Sieve.generate (pathImagePresieve S q hq) ∈ J q.1}
  top_mem' p q hq := by
    have htop : Sieve.generate (pathImagePresieve (⊤ : Sieve p) q hq) = ⊤ := by
      ext d g
      simp only [Sieve.top_apply, iff_true]
      refine ⟨q.1, g, 𝟙 q.1, ⟨q, le_rfl, trivial, rfl, ?_⟩, Category.comp_id g⟩
      change 𝟙 (pathEndpoint.obj q) ≫ pathEndpoint.map (homOfLE le_rfl) = 𝟙 (pathEndpoint.obj q)
      rw [Category.id_comp]
      exact pathEndpoint.map_id q
    rw [htop]
    exact J.top_mem q.1
  pullback_stable' {p p'} S f hS q hq := by
    have hle : q ≤ p := hq.trans (leOfHom f)
    refine J.superset_covering ?_ (hS q hle)
    intro d g ⟨e, a, b, ⟨r, hrq, hrS, hd, hrb⟩, hcomp⟩
    exact ⟨e, a, b, ⟨r, hrq, hrS, hd, hrb⟩, hcomp⟩
  transitive' {p} S hS R hR q hq := by
    refine J.transitive (hS q hq) _ ?_
    intro d g hg
    obtain ⟨e, a, b, ⟨r, hrq, hrS, hd, hrb⟩, hcomp⟩ := hg
    subst hd; subst hcomp
    let r' := r.extend a
    have hr'r : r' ≤ r := r.extend_le a
    have hr'S : S (homOfLE (hr'r.trans (hrq.trans hq))) :=
      S.downward_closed hrS (homOfLE hr'r)
    have hcov := hR hr'S r' le_rfl
    refine J.superset_covering ?_ hcov
    intro x k ⟨y, u, v, ⟨s, hsr', hsR, hy, hsv⟩, hcomp2⟩
    subst hy; subst hcomp2
    change (Sieve.generate (pathImagePresieve R q hq)).arrows ((u ≫ v) ≫ a ≫ b)
    have hsq : s ≤ q := hsr'.trans (hr'r.trans hrq)
    have hrb' : pathEndpoint.map (homOfLE hrq) = b := by
      rw [eqToHom_refl] at hrb
      exact (Category.id_comp (pathEndpoint.map (homOfLE hrq))).symm.trans hrb
    have hsv' : pathEndpoint.map (homOfLE hsr') = v := by
      rw [eqToHom_refl] at hsv
      exact (Category.id_comp (pathEndpoint.map (homOfLE hsr'))).symm.trans hsv
    have hmap : pathEndpoint.map (homOfLE hsq) = v ≫ a ≫ b := by
      have hcomp : (homOfLE hsq : s ⟶ q) = homOfLE hsr' ≫ homOfLE hr'r ≫ homOfLE hrq := rfl
      rw [hcomp, pathEndpoint.map_comp, pathEndpoint.map_comp, hsv', pathEndpoint_extend, hrb']
      rfl
    refine ⟨s.1, u, v ≫ a ≫ b, ⟨s, hsq, hsR, rfl, ?_⟩, by simp [Category.assoc]⟩
    change 𝟙 (pathEndpoint.obj s) ≫ pathEndpoint.map (homOfLE hsq) = v ≫ a ≫ b
    rw [Category.id_comp]
    exact hmap

/-- Precomposition along `pathEndpoint : PathPoset C ⥤ C` preserves and reflects local
equivalences. -/
theorem isLocalEquivalence_iff_pathTopology (J : GrothendieckTopology C)
    {F G : Cᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G) :
    IsLocalEquivalence J f ↔
      IsLocalEquivalence (pathTopology J) (Functor.whiskerLeft (pathEndpoint (C := C)).op f) := by
  rw [isLocalEquivalence_iff_simplex_sieve, isLocalEquivalence_iff_simplex_sieve]
  constructor
  · intro hf p n u v hsq q hq
    have hSJ := J.pullback_stable (pathEndpoint.map (homOfLE hq)) (hf p.1 n u v hsq)
    refine J.superset_covering ?_ hSJ
    intro d g hg
    let r := q.extend g
    have hrq : r ≤ q := q.extend_le g
    have hrp : pathEndpoint.map (homOfLE (hrq.trans hq)) = g ≫ pathEndpoint.map (homOfLE hq) := by
      have hc : (homOfLE (hrq.trans hq) : r ⟶ p) = homOfLE hrq ≫ homOfLE hq := rfl
      rw [hc, pathEndpoint.map_comp, pathEndpoint_extend]
      rfl
    have hlift : HasTopologicalSimplexRelLift (toTop.map (f.app (op d)))
        (u ≫ toTop.map (F.map (pathEndpoint.map (homOfLE (hrq.trans hq))).op))
        (v ≫ toTop.map (G.map (pathEndpoint.map (homOfLE (hrq.trans hq))).op)) := by
      rw [hrp]
      exact hg
    refine ⟨d, 𝟙 d, g, ⟨r, hrq, hlift, rfl, ?_⟩, Category.id_comp g⟩
    change 𝟙 (pathEndpoint.obj r) ≫ pathEndpoint.map (homOfLE hrq) = g
    rw [Category.id_comp]
    exact pathEndpoint_extend q g
  · intro hf c n u v hsq
    let p : PathPoset C := ⟨c, .nil c⟩
    have hcov := hf p n u v hsq p le_rfl
    refine J.superset_covering ?_ hcov
    intro d g ⟨e, a, b, ⟨r, hrp, hrS, he, hrb⟩, hcomp⟩
    subst he; subst hcomp
    have hb : (simplexRelLiftSieve f u v).arrows b := by
      have hrb' : pathEndpoint.map (homOfLE hrp) = b := by
        rw [eqToHom_refl] at hrb
        exact (Category.id_comp (pathEndpoint.map (homOfLE hrp))).symm.trans hrb
      rw [← hrb']
      exact hrS
    exact (simplexRelLiftSieve f u v).downward_closed hb a

end PathPoset

/-! ### Section 2: Frame of `K`-closed downsets and dense-subsite equivalence -/

section FrameOfClosedDownsets

variable {P : Type u} [PartialOrder P]

/-- Sieve on `p` determined by a downward-closed subset `U ⊆ P`. -/
@[expose] def sieveOfLowerSet (U : Set P) (hU : IsLowerSet U) (p : P) : Sieve p where
  arrows q _ := q ∈ U
  downward_closed {_ _} _ hq f := hU (leOfHom f) hq

/-- A `K`-closed downward-closed subset of `(P, K)`. -/
structure ClosedDownset (K : GrothendieckTopology P) : Type u where
  carrier : Set P
  isLower : IsLowerSet carrier
  isClosed : ∀ p : P, sieveOfLowerSet carrier isLower p ∈ K p → p ∈ carrier

theorem ClosedDownset.ext {K : GrothendieckTopology P} {U V : ClosedDownset K}
    (h : U.carrier = V.carrier) : U = V := by
  cases U; cases V; simp only at h; subst h; rfl

/-- One-step `K`-closure of any lower set `S ⊆ P` (already `K`-closed by transitivity of `K`). -/
@[expose] def closedDownsetClosure (K : GrothendieckTopology P) (S : Set P) (hS : IsLowerSet S) :
    ClosedDownset K where
  carrier := {p : P | sieveOfLowerSet S hS p ∈ K p}
  isLower := fun {_ _} hpq hp ↦ by
    have hpb := K.pullback_stable (homOfLE hpq) hp
    refine K.superset_covering ?_ hpb
    intro r _ hr
    exact hr
  isClosed := fun p hp ↦ by
    refine K.transitive hp _ ?_
    intro q _ hq
    refine K.superset_covering ?_ hq
    intro r _ hr
    exact hr

theorem subset_closedDownsetClosure (K : GrothendieckTopology P) (S : Set P) (hS : IsLowerSet S) :
    S ⊆ (closedDownsetClosure K S hS).carrier := by
  intro p hp
  change sieveOfLowerSet S hS p ∈ K p
  have htop : sieveOfLowerSet S hS p = ⊤ := by
    ext q f
    simp only [Sieve.top_apply, iff_true]
    exact hS (leOfHom f) hp
  rw [htop]
  exact K.top_mem p

theorem closedDownsetClosure_le {K : GrothendieckTopology P} {S : Set P} {hS : IsLowerSet S}
    {U : ClosedDownset K} (h : S ⊆ U.carrier) :
    (closedDownsetClosure K S hS).carrier ⊆ U.carrier := by
  intro p hp
  apply U.isClosed p
  refine K.superset_covering ?_ hp
  intro q _ hq
  exact h hq

/-- Heyting implication of a lower set `S` and a `K`-closed downset `V`. -/
@[expose] def closedDownsetHImp {K : GrothendieckTopology P} (S : Set P) (hS : IsLowerSet S)
    (V : ClosedDownset K) : ClosedDownset K where
  carrier := {p : P | ∀ q ≤ p, q ∈ S → q ∈ V.carrier}
  isLower := fun {_ _} h hp₁ q hq hqS ↦ hp₁ q (hq.trans h) hqS
  isClosed := fun p hp q hqp hqS ↦ by
    apply V.isClosed q
    have hpb := K.pullback_stable (homOfLE hqp) hp
    refine K.superset_covering ?_ hpb
    intro r f hr
    exact hr r le_rfl (hS (leOfHom f) hqS)

instance (K : GrothendieckTopology P) : Order.Frame (ClosedDownset K) where
  le U V := U.carrier ⊆ V.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := ClosedDownset.ext (Set.Subset.antisymm h₁ h₂)
  top := ⟨Set.univ, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  le_top _ _ _ := trivial
  bot := closedDownsetClosure K ∅ isLowerSet_empty
  bot_le U := closedDownsetClosure_le (Set.empty_subset U.carrier)
  sup U V := closedDownsetClosure K (U.carrier ∪ V.carrier) (U.isLower.union V.isLower)
  le_sup_left U V := Set.subset_union_left.trans (subset_closedDownsetClosure K _ _)
  le_sup_right U V := Set.subset_union_right.trans (subset_closedDownsetClosure K _ _)
  sup_le _ _ _ h₁ h₂ := closedDownsetClosure_le (Set.union_subset h₁ h₂)
  inf U V :=
    ⟨U.carrier ∩ V.carrier, U.isLower.inter V.isLower, fun p hp ↦
      ⟨U.isClosed p (K.superset_covering (fun _ _ (h : _ ∈ U.carrier ∩ V.carrier) ↦ h.1) hp),
       V.isClosed p (K.superset_covering (fun _ _ (h : _ ∈ U.carrier ∩ V.carrier) ↦ h.2) hp)⟩⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  sSup s := closedDownsetClosure K (⋃ U ∈ s, U.carrier)
    (isLowerSet_iUnion fun U ↦ isLowerSet_iUnion fun _ ↦ U.isLower)
  isLUB_sSup s := ⟨fun U hU ↦ (Set.subset_biUnion_of_mem hU).trans
      (subset_closedDownsetClosure K _ _),
    fun V hV ↦ closedDownsetClosure_le (Set.iUnion₂_subset fun U hU ↦ hV hU)⟩
  sInf s :=
    ⟨⋂ U ∈ s, U.carrier, isLowerSet_iInter fun U ↦ isLowerSet_iInter fun _ ↦ U.isLower,
      fun p hp ↦ Set.mem_iInter₂.2 fun U hU ↦
        U.isClosed p (K.superset_covering (fun _ _ (h : _ ∈ ⋂ U ∈ s, U.carrier) ↦
          Set.mem_iInter₂.1 h U hU) hp)⟩
  isGLB_sInf s := ⟨fun U hU ↦ Set.biInter_subset_of_mem hU,
    fun V hV ↦ Set.subset_iInter₂ fun U hU ↦ hV hU⟩
  himp U V := closedDownsetHImp U.carrier U.isLower V
  le_himp_iff A U V := by
    constructor
    · intro h p ⟨hpA, hpU⟩
      exact h hpA p le_rfl hpU
    · intro h p hpA q hqp hqU
      exact h ⟨A.isLower hqp hpA, hqU⟩
  compl U := closedDownsetHImp U.carrier U.isLower (closedDownsetClosure K ∅ isLowerSet_empty)
  himp_bot _ := rfl

theorem closedDownset_le_iff {K : GrothendieckTopology P} {U V : ClosedDownset K} :
    U ≤ V ↔ U.carrier ⊆ V.carrier := Iff.rfl

/-- Canonical Grothendieck topology on a frame `L`: a sieve `S` on `u` covers iff `⨆_{v ∈ S} v = u`. -/
@[expose] def frameTopology (L : Type u) [Order.Frame L] : GrothendieckTopology L where
  sieves u := {S : Sieve u | ⨆ (v : L) (_ : ∃ h : v ≤ u, S (homOfLE h)), v = u}
  top_mem' u := le_antisymm
    (iSup₂_le fun _ ⟨h, _⟩ ↦ h)
    (le_iSup₂_of_le u ⟨le_rfl, trivial⟩ le_rfl)
  pullback_stable' {u v} S f hS := by
    have hvu : v ≤ u := leOfHom f
    apply le_antisymm
    · exact iSup₂_le fun _ ⟨h, _⟩ ↦ h
    · calc v = v ⊓ u := (inf_eq_left.2 hvu).symm
        _ = v ⊓ ⨆ (w : L) (_ : ∃ h : w ≤ u, S (homOfLE h)), w := by rw [hS]
        _ = ⨆ (w : L) (_ : ∃ h : w ≤ u, S (homOfLE h)), v ⊓ w := by
            simp only [inf_iSup_eq]
        _ ≤ ⨆ (z : L) (_ : ∃ h : z ≤ v, (S.pullback f) (homOfLE h)), z := by
            refine iSup₂_le fun w ⟨hw, hwS⟩ ↦ ?_
            refine le_iSup₂_of_le (v ⊓ w) ⟨inf_le_left, ?_⟩ le_rfl
            exact S.downward_closed hwS (homOfLE inf_le_right)
  transitive' {u} S hS R hR := by
    apply le_antisymm
    · exact iSup₂_le fun _ ⟨h, _⟩ ↦ h
    · calc u = ⨆ (w : L) (_ : ∃ h : w ≤ u, S (homOfLE h)), w := hS.symm
        _ ≤ ⨆ (z : L) (_ : ∃ h : z ≤ u, R (homOfLE h)), z := by
            refine iSup₂_le fun w ⟨hw, hwS⟩ ↦ ?_
            have hRw : ⨆ (z : L) (_ : ∃ h : z ≤ w, (R.pullback (homOfLE hw)) (homOfLE h)), z = w :=
              hR hwS
            calc w = ⨆ (z : L) (_ : ∃ h : z ≤ w, (R.pullback (homOfLE hw)) (homOfLE h)), z := hRw.symm
              _ ≤ ⨆ (z : L) (_ : ∃ h : z ≤ u, R (homOfLE h)), z :=
                iSup₂_le fun z ⟨hz, hzR⟩ ↦ le_iSup₂_of_le z ⟨hz.trans hw, hzR⟩ le_rfl

/-- Functor `P ⥤ ClosedDownset K` sending `p` to `cl_K(↓p)`. -/
@[expose] def toClosedDownset (K : GrothendieckTopology P) : P ⥤ ClosedDownset K where
  obj p := closedDownsetClosure K (Set.Iic p) (IsLowerSet.Iic p)
  map {p q} f := homOfLE (closedDownset_le_iff.2 (closedDownsetClosure_le
    (Set.Iic_subset_Iic.2 (leOfHom f) |>.trans (subset_closedDownsetClosure K _ _))))

theorem mem_toClosedDownset_iff (K : GrothendieckTopology P) (p q : P) :
    q ∈ ((toClosedDownset K).obj p).carrier ↔ sieveOfLowerSet (Set.Iic p) (IsLowerSet.Iic p) q ∈ K q :=
  Iff.rfl

theorem toClosedDownset_iSup_eq (K : GrothendieckTopology P) (U : ClosedDownset K) :
    ⨆ (p : P) (_ : p ∈ U.carrier), (toClosedDownset K).obj p = U := by
  apply le_antisymm
  · refine iSup₂_le fun p hp ↦ closedDownset_le_iff.2 (closedDownsetClosure_le ?_)
    intro q (hqp : q ≤ p)
    exact U.isLower hqp hp
  · rw [closedDownset_le_iff]
    intro p hp
    have h1 : (toClosedDownset K).obj p ≤
        ⨆ (q : P) (_ : q ∈ U.carrier), (toClosedDownset K).obj q :=
      le_iSup₂_of_le p hp le_rfl
    exact closedDownset_le_iff.1 h1 (subset_closedDownsetClosure K (Set.Iic p) (IsLowerSet.Iic p) le_rfl)

/-- `(P, K)` is a dense subsite of `(ClosedDownset K, frameTopology (ClosedDownset K))`. -/
instance isDenseSubsite_toClosedDownset (K : GrothendieckTopology P) :
    (toClosedDownset K).IsDenseSubsite K (frameTopology (ClosedDownset K)) where
  isCoverDense' := ⟨fun U ↦ by
    apply le_antisymm
    · exact iSup₂_le fun _ ⟨h, _⟩ ↦ h
    · calc U = ⨆ (p : P) (_ : p ∈ U.carrier), (toClosedDownset K).obj p :=
          (toClosedDownset_iSup_eq K U).symm
        _ ≤ _ := by
          refine iSup₂_le fun p hp ↦ ?_
          have hle : (toClosedDownset K).obj p ≤ U :=
            closedDownset_le_iff.2 (closedDownsetClosure_le fun q (hqp : q ≤ p) ↦ U.isLower hqp hp)
          exact le_iSup₂_of_le ((toClosedDownset K).obj p)
            ⟨hle, ⟨⟨p, 𝟙 _, homOfLE hle, Category.id_comp _⟩⟩⟩ le_rfl⟩
  isLocallyFull' := ⟨fun {p q} f ↦ by
    apply le_antisymm
    · exact iSup₂_le fun _ ⟨h, _⟩ ↦ h
    · have hpq : p ∈ ((toClosedDownset K).obj q).carrier :=
        closedDownset_le_iff.1 (leOfHom f) (subset_closedDownsetClosure K _ _ le_rfl)
      have hcov : sieveOfLowerSet (Set.Iic q) (IsLowerSet.Iic q) p ∈ K p := hpq
      rw [closedDownset_le_iff]
      intro x hx
      have hx' : sieveOfLowerSet (Set.Iic p) (IsLowerSet.Iic p) x ∈ K x := hx
      let W := ⨆ (v : ClosedDownset K)
        (_ : ∃ h : v ≤ (toClosedDownset K).obj p,
          ((toClosedDownset K).imageSieve f).functorPushforward (toClosedDownset K) (homOfLE h)), v
      apply W.isClosed x
      refine K.transitive hx' _ ?_
      intro y _ (hy : y ≤ p)
      have hcov_y := K.pullback_stable (homOfLE hy) hcov
      refine K.superset_covering ?_ hcov_y
      intro z fz (hz : z ≤ q)
      have hzp : z ≤ p := (leOfHom fz).trans hy
      have himg : ((toClosedDownset K).imageSieve f).arrows (homOfLE hzp) :=
        ⟨homOfLE hz, Subsingleton.elim _ _⟩
      have hpush : (((toClosedDownset K).imageSieve f).functorPushforward (toClosedDownset K)).arrows
          ((toClosedDownset K).map (homOfLE hzp)) :=
        ⟨z, homOfLE hzp, 𝟙 _, himg, by simp⟩
      have hleW : (toClosedDownset K).obj z ≤ W :=
        le_iSup₂_of_le ((toClosedDownset K).obj z)
          ⟨leOfHom ((toClosedDownset K).map (homOfLE hzp)), hpush⟩ le_rfl
      exact closedDownset_le_iff.1 hleW (subset_closedDownsetClosure K _ _ le_rfl)⟩
  isLocallyFaithful' := ⟨fun {p q} f₁ f₂ _ ↦ by
    have heq : f₁ = f₂ := Subsingleton.elim f₁ f₂
    subst heq
    apply le_antisymm
    · exact iSup₂_le fun _ ⟨h, _⟩ ↦ h
    · refine le_iSup₂_of_le ((toClosedDownset K).obj p) ⟨le_rfl, ?_⟩ le_rfl
      exact ⟨p, 𝟙 p, 𝟙 _, rfl, by simp⟩⟩
  functorPushforward_mem_iff := fun {p} {S} ↦ by
    constructor
    · intro hcov
      let U : ClosedDownset K := closedDownsetClosure K {q : P | ∃ h : q ≤ p, S (homOfLE h)}
        (fun {_ _} hq ⟨h₁, hS₁⟩ ↦ ⟨hq.trans h₁, S.downward_closed hS₁ (homOfLE hq)⟩)
      have hleU : ⨆ (v : ClosedDownset K)
          (_ : ∃ h : v ≤ (toClosedDownset K).obj p,
            S.functorPushforward (toClosedDownset K) (homOfLE h)), v ≤ U := by
        refine iSup₂_le fun v ⟨_, ⟨q, f, g, hfS, _⟩⟩ ↦ ?_
        have hvq : v ≤ (toClosedDownset K).obj q := leOfHom g
        refine hvq.trans (closedDownset_le_iff.2 (closedDownsetClosure_le fun r (hrq : r ≤ q) ↦ ?_))
        exact subset_closedDownsetClosure K _ _ ⟨hrq.trans (leOfHom f), S.downward_closed hfS (homOfLE hrq)⟩
      rw [hcov] at hleU
      have hpU : p ∈ U.carrier := closedDownset_le_iff.1 hleU (subset_closedDownsetClosure K _ _ le_rfl)
      refine K.superset_covering ?_ hpU
      intro q _ ⟨_, hqS⟩
      exact hqS
    · intro hS
      apply le_antisymm
      · exact iSup₂_le fun _ ⟨h, _⟩ ↦ h
      · let W := ⨆ (v : ClosedDownset K)
          (_ : ∃ h : v ≤ (toClosedDownset K).obj p,
            S.functorPushforward (toClosedDownset K) (homOfLE h)), v
        refine closedDownset_le_iff.2 (closedDownsetClosure_le fun q (hqp : q ≤ p) ↦ ?_)
        apply W.isClosed q
        refine K.superset_covering ?_ (K.pullback_stable (homOfLE hqp) hS)
        intro r fr hrS
        have hrp : r ≤ p := (leOfHom fr).trans hqp
        have hpush : (S.functorPushforward (toClosedDownset K)).arrows
            ((toClosedDownset K).map (homOfLE hrp)) :=
          ⟨r, homOfLE hrp, 𝟙 _, hrS, by simp⟩
        have hleW : (toClosedDownset K).obj r ≤ W :=
          le_iSup₂_of_le ((toClosedDownset K).obj r)
            ⟨leOfHom ((toClosedDownset K).map (homOfLE hrp)), hpush⟩ le_rfl
        exact closedDownset_le_iff.1 hleW (subset_closedDownsetClosure K _ _ le_rfl)

/-- Equivalence of sheaf categories `Sheaf K (Type u) ≌ Sheaf (frameTopology (ClosedDownset K)) (Type u)`. -/
def closedDownsetSheafEquiv (K : GrothendieckTopology P) :
    Sheaf K (Type u) ≌ Sheaf (frameTopology (ClosedDownset K)) (Type u) :=
  Functor.IsDenseSubsite.sheafEquiv K (frameTopology (ClosedDownset K))
    (toClosedDownset K) (Type u)

end FrameOfClosedDownsets

/-! ### Section 3: Complete Boolean cover `BoolCover L` and frame embedding `boolMap` -/

section BooleanCover

variable (L : Type u) [Order.Frame L]

/-- The poset of non-ordered pairs `(u, w)` with `¬ (u ≤ w)` in a frame `L`, ordered by
`(u₁, w₁) ≤ (u₂, w₂) ↔ u₁ ≤ u₂ ∧ w₂ ≤ w₁`. -/
structure BPoset : Type u where
  fst : L
  snd : L
  not_le : ¬ (fst ≤ snd)

theorem BPoset.ext {L : Type u} [Order.Frame L] {x y : BPoset L}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; simp only at h₁ h₂; subst h₁; subst h₂; rfl

instance : PartialOrder (BPoset L) where
  le x y := x.fst ≤ y.fst ∧ y.snd ≤ x.snd
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩
  le_antisymm _ _ h₁ h₂ := BPoset.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₂.2 h₁.2)

/-- The complete Boolean algebra of `¬¬`-closed downward-closed subsets of `BPoset L`. -/
structure BoolCover : Type u where
  carrier : Set (BPoset L)
  isLower : IsLowerSet carrier
  isDenseClosed : ∀ x : BPoset L, (∀ y ≤ x, ∃ z ≤ y, z ∈ carrier) → x ∈ carrier

theorem BoolCover.ext {L : Type u} [Order.Frame L] {A B : BoolCover L}
    (h : A.carrier = B.carrier) : A = B := by
  cases A; cases B; simp only at h; subst h; rfl

/-- `¬¬`-closure of any subset `S ⊆ BPoset L`. -/
@[expose] def boolDenseClosure {L : Type u} [Order.Frame L] (S : Set (BPoset L)) : BoolCover L where
  carrier := {x : BPoset L | ∀ y ≤ x, ∃ z ≤ y, z ∈ S}
  isLower := fun {_ _} h hx w hw ↦ hx w (hw.trans h)
  isDenseClosed := fun _ hx y hy ↦ by
    obtain ⟨w, hwy, hw⟩ := hx y hy
    obtain ⟨z, hzw, hz⟩ := hw w le_rfl
    exact ⟨z, hzw.trans hwy, hz⟩

theorem subset_boolDenseClosure {L : Type u} [Order.Frame L] (S : Set (BPoset L))
    (hS : IsLowerSet S) : S ⊆ (boolDenseClosure S).carrier :=
  fun _ hx _ hy ↦ ⟨_, le_rfl, hS hy hx⟩

theorem boolDenseClosure_le {L : Type u} [Order.Frame L] {S : Set (BPoset L)} {D : BoolCover L}
    (h : S ⊆ D.carrier) : (boolDenseClosure S).carrier ⊆ D.carrier :=
  fun x hx ↦ D.isDenseClosed x fun y hy ↦
    let ⟨z, hzy, hz⟩ := hx y hy
    ⟨z, hzy, h hz⟩

instance : CompleteBooleanAlgebra (BoolCover L) where
  le A B := A.carrier ⊆ B.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h₁ h₂ := BoolCover.ext (Set.Subset.antisymm h₁ h₂)
  top := ⟨Set.univ, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  le_top _ _ _ := trivial
  bot := ⟨∅, isLowerSet_empty, fun x hx ↦
    let ⟨_, _, h⟩ := hx x le_rfl; h⟩
  bot_le _ := Set.empty_subset _
  sup A B := boolDenseClosure (A.carrier ∪ B.carrier)
  le_sup_left A B := Set.subset_union_left.trans
    (subset_boolDenseClosure _ (A.isLower.union B.isLower))
  le_sup_right A B := Set.subset_union_right.trans
    (subset_boolDenseClosure _ (A.isLower.union B.isLower))
  sup_le _ _ _ h₁ h₂ := boolDenseClosure_le (Set.union_subset h₁ h₂)
  inf A B := ⟨A.carrier ∩ B.carrier, A.isLower.inter B.isLower, fun x hx ↦
    ⟨A.isDenseClosed x fun y hy ↦ let ⟨z, hzy, hz⟩ := hx y hy; ⟨z, hzy, hz.1⟩,
     B.isDenseClosed x fun y hy ↦ let ⟨z, hzy, hz⟩ := hx y hy; ⟨z, hzy, hz.2⟩⟩⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  le_sup_inf A B C x := fun ⟨hxAB, hxAC⟩ y hy ↦ by
    obtain ⟨z₁, hz₁y, hz₁⟩ := hxAB y hy
    rcases hz₁ with hz₁A | hz₁B
    · exact ⟨z₁, hz₁y, Or.inl hz₁A⟩
    · obtain ⟨z₂, hz₂z₁, hz₂⟩ := hxAC z₁ (hz₁y.trans hy)
      rcases hz₂ with hz₂A | hz₂C
      · exact ⟨z₂, hz₂z₁.trans hz₁y, Or.inl hz₂A⟩
      · exact ⟨z₂, hz₂z₁.trans hz₁y, Or.inr ⟨B.isLower hz₂z₁ hz₁B, hz₂C⟩⟩
  sSup s := boolDenseClosure (⋃ A ∈ s, A.carrier)
  isLUB_sSup s := ⟨fun A hA ↦ (Set.subset_biUnion_of_mem hA).trans
      (subset_boolDenseClosure _ (isLowerSet_iUnion fun B ↦ isLowerSet_iUnion fun _ ↦ B.isLower)),
    fun B hB ↦ boolDenseClosure_le (Set.iUnion₂_subset fun A hA ↦ hB hA)⟩
  sInf s := ⟨⋂ A ∈ s, A.carrier,
    isLowerSet_iInter fun A ↦ isLowerSet_iInter fun _ ↦ A.isLower,
    fun x hx ↦ Set.mem_iInter₂.2 fun A hA ↦
      A.isDenseClosed x fun y hy ↦
        let ⟨z, hzy, hz⟩ := hx y hy; ⟨z, hzy, Set.mem_iInter₂.1 hz A hA⟩⟩
  isGLB_sInf s := ⟨fun A hA ↦ Set.biInter_subset_of_mem hA,
    fun B hB ↦ Set.subset_iInter₂ fun A hA ↦ hB hA⟩
  compl A := ⟨{x : BPoset L | ∀ y ≤ x, y ∉ A.carrier},
    fun {_ _} h hx w hw ↦ hx w (hw.trans h),
    fun x hx y hy hyA ↦ by
      obtain ⟨z, hzy, hz⟩ := hx y hy
      exact hz z le_rfl (A.isLower hzy hyA)⟩
  inf_compl_le_bot A x := by
    rintro ⟨hxA, hxC⟩
    exact hxC x le_rfl hxA
  top_le_sup_compl A x _ := fun y _ ↦ by
    by_cases h : ∃ z ≤ y, z ∈ A.carrier
    · obtain ⟨z, hzy, hz⟩ := h
      exact ⟨z, hzy, Or.inl hz⟩
    · refine ⟨y, le_rfl, Or.inr fun w hwy hwA ↦ h ⟨w, hwy, hwA⟩⟩
  himp A B := ⟨{x : BPoset L | ∀ y ≤ x, y ∈ A.carrier → y ∈ B.carrier},
    fun {_ _} h hx w hw ↦ hx w (hw.trans h),
    fun x hx y hy hyA ↦ B.isDenseClosed y fun w hwy ↦ by
      obtain ⟨z, hzw, hz⟩ := hx w (hwy.trans hy)
      exact ⟨z, hzw, hz z le_rfl (A.isLower (hzw.trans hwy) hyA)⟩⟩
  sdiff A B := ⟨A.carrier ∩ {x : BPoset L | ∀ y ≤ x, y ∉ B.carrier},
    A.isLower.inter fun {_ _} h hx w hw ↦ hx w (hw.trans h),
    fun x hx ↦ ⟨A.isDenseClosed x fun y hy ↦ let ⟨z, hzy, hz⟩ := hx y hy; ⟨z, hzy, hz.1⟩,
      fun y hy hyB ↦ by
        obtain ⟨z, hzy, hz⟩ := hx y hy
        exact hz.2 z le_rfl (B.isLower hzy hyB)⟩⟩
  sdiff_eq _ _ := rfl
  himp_eq A B := by
    apply BoolCover.ext; ext x
    constructor
    · intro hx y hy
      by_cases h : ∃ z ≤ y, z ∈ A.carrier
      · obtain ⟨z, hzy, hzA⟩ := h
        exact ⟨z, hzy, Or.inl (hx z (hzy.trans hy) hzA)⟩
      · exact ⟨y, le_rfl, Or.inr fun w hwy hwA ↦ h ⟨w, hwy, hwA⟩⟩
    · intro hx y hy hyA
      apply B.isDenseClosed y
      intro w hwy
      obtain ⟨z, hzw, hz⟩ := hx w (hwy.trans hy)
      rcases hz with hzB | hzC
      · exact ⟨z, hzw, hzB⟩
      · exact False.elim (hzC z le_rfl (A.isLower (hzw.trans hwy) hyA))

theorem boolCover_le_iff {L : Type u} [Order.Frame L] {A B : BoolCover L} :
    A ≤ B ↔ A.carrier ⊆ B.carrier := Iff.rfl

/-- Order-reflecting frame homomorphism `L → BoolCover L`. -/
@[expose] def boolMap {L : Type u} [Order.Frame L] (a : L) : BoolCover L :=
  boolDenseClosure {x : BPoset L | x.fst ≤ a ⊔ x.snd}

theorem isLowerSet_boolMapGen {L : Type u} [Order.Frame L] (a : L) :
    IsLowerSet {x : BPoset L | x.fst ≤ a ⊔ x.snd} :=
  fun {_ _} h hx ↦ h.1.trans (hx.trans (sup_le_sup_left h.2 a))

theorem boolMap_mono {L : Type u} [Order.Frame L] : Monotone (boolMap (L := L)) := by
  intro a b hab
  rw [boolCover_le_iff]
  intro x hx y hy
  obtain ⟨z, hzy, hz⟩ := hx y hy
  exact ⟨z, hzy, hz.trans (sup_le_sup_right hab _)⟩

theorem boolMap_top {L : Type u} [Order.Frame L] : boolMap (⊤ : L) = ⊤ := by
  apply BoolCover.ext; ext x
  change (∀ y ≤ x, ∃ z ≤ y, z.fst ≤ ⊤ ⊔ z.snd) ↔ x ∈ (Set.univ : Set (BPoset L))
  simp only [Set.mem_univ, iff_true]
  exact fun y _ ↦ ⟨y, le_rfl, by simp⟩

theorem boolMap_bot {L : Type u} [Order.Frame L] : boolMap (⊥ : L) = ⊥ := by
  apply BoolCover.ext; ext x
  change (∀ y ≤ x, ∃ z ≤ y, z.fst ≤ ⊥ ⊔ z.snd) ↔ x ∈ (∅ : Set (BPoset L))
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  obtain ⟨z, -, hz⟩ := hx x le_rfl
  rw [bot_sup_eq] at hz
  exact z.not_le hz

theorem boolMap_inf {L : Type u} [Order.Frame L] (a b : L) :
    boolMap (a ⊓ b) = boolMap a ⊓ boolMap b := by
  apply le_antisymm
  · exact le_inf (boolMap_mono inf_le_left) (boolMap_mono inf_le_right)
  · rw [boolCover_le_iff]
    intro x ⟨hxa, hxb⟩ y hy
    obtain ⟨z₁, hz₁y, hz₁a⟩ := hxa y hy
    obtain ⟨z₂, hz₂z₁, hz₂b⟩ := hxb z₁ (hz₁y.trans hy)
    have hz₂a : z₂.fst ≤ a ⊔ z₂.snd := isLowerSet_boolMapGen a hz₂z₁ hz₁a
    refine ⟨z₂, hz₂z₁.trans hz₁y, ?_⟩
    show z₂.fst ≤ (a ⊓ b) ⊔ z₂.snd
    rw [sup_inf_right]
    exact le_inf hz₂a hz₂b

theorem boolMap_iSup {L : Type u} [Order.Frame L] {ι : Type*} (a : ι → L) :
    boolMap (⨆ i, a i) = ⨆ i, boolMap (a i) := by
  apply le_antisymm
  · rw [boolCover_le_iff]
    intro x hx y hy
    obtain ⟨z, hzy, hz⟩ := hx y hy
    have hnot : ¬ (∀ i, z.fst ⊓ a i ≤ z.snd) := by
      intro hall
      apply z.not_le
      calc z.fst = z.fst ⊓ ((⨆ i, a i) ⊔ z.snd) := (inf_eq_left.2 hz).symm
        _ = (⨆ i, z.fst ⊓ a i) ⊔ (z.fst ⊓ z.snd) := by rw [inf_sup_left, inf_iSup_eq]
        _ ≤ z.snd ⊔ z.snd := sup_le_sup (iSup_le hall) inf_le_right
        _ = z.snd := sup_idem _
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    let z' : BPoset L := ⟨z.fst ⊓ a i, z.snd, hi⟩
    have hz'z : z' ≤ z := ⟨inf_le_left, le_rfl⟩
    refine ⟨z', hz'z.trans hzy, Set.mem_iUnion₂.2 ⟨boolMap (a i), ⟨i, rfl⟩, ?_⟩⟩
    exact subset_boolDenseClosure _ (isLowerSet_boolMapGen (a i))
      (inf_le_right.trans le_sup_left)
  · exact iSup_le fun i ↦ boolMap_mono (le_iSup a i)

theorem le_of_boolMap_le {L : Type u} [Order.Frame L] {a b : L}
    (h : boolMap a ≤ boolMap b) : a ≤ b := by
  by_contra hnot
  let x : BPoset L := ⟨a, b, hnot⟩
  have hxa : x ∈ (boolMap a).carrier :=
    subset_boolDenseClosure _ (isLowerSet_boolMapGen a) le_sup_left
  obtain ⟨z, hzx, hzb⟩ := boolCover_le_iff.1 h hxa x le_rfl
  exact z.not_le (hzb.trans (sup_le hzx.2 le_rfl))

/-- Functorial form of `boolMap : L → BoolCover L`. -/
@[expose] def boolMapFunctor : L ⥤ BoolCover L := (boolMap_mono (L := L)).functor

instance : RepresentablyFlat (boolMapFunctor L) := by
  refine ⟨fun b ↦ ?_⟩
  have hne : Nonempty (StructuredArrow b (boolMapFunctor L)) :=
    ⟨StructuredArrow.mk (Y := (⊤ : L)) (homOfLE (by change b ≤ boolMap ⊤; rw [boolMap_top]; exact le_top))⟩
  have hmin : ∀ X Y : StructuredArrow b (boolMapFunctor L),
      ∃ Z : StructuredArrow b (boolMapFunctor L),
        Nonempty (Z ⟶ X) ∧ Nonempty (Z ⟶ Y) := fun X Y ↦ by
    let w : L := X.right ⊓ Y.right
    have hbw : b ≤ boolMap w := by
      change b ≤ boolMap (X.right ⊓ Y.right)
      rw [boolMap_inf]
      exact le_inf (leOfHom X.hom) (leOfHom Y.hom)
    let Z : StructuredArrow b (boolMapFunctor L) := StructuredArrow.mk (Y := w) (homOfLE hbw)
    exact ⟨Z, ⟨StructuredArrow.homMk (homOfLE inf_le_left) (Subsingleton.elim _ _)⟩,
      ⟨StructuredArrow.homMk (homOfLE inf_le_right) (Subsingleton.elim _ _)⟩⟩
  have heq : ∀ {X Y : StructuredArrow b (boolMapFunctor L)} (f g : X ⟶ Y),
      ∃ (Z : StructuredArrow b (boolMapFunctor L)) (h : Z ⟶ X), h ≫ f = h ≫ g := fun {X Y} f g ↦
    ⟨X, 𝟙 X, by
      ext
      exact Subsingleton.elim _ _⟩
  exact {
    cone_objs := fun X Y ↦ by
      obtain ⟨Z, ⟨f⟩, ⟨g⟩⟩ := hmin X Y
      exact ⟨Z, f, g, trivial⟩
    cone_maps := fun _ _ f g ↦ heq f g
    nonempty := hne }

instance isContinuous_boolMapFunctor :
    (boolMapFunctor L).IsContinuous (frameTopology L) (frameTopology (BoolCover L)) where
  op_comp_isSheaf_of_types G := by
    intro u S hS x hx
    have hsup : ⨆ (v : L) (_ : ∃ h : v ≤ u, S (homOfLE h)), boolMap v = boolMap u := by
      calc ⨆ (v : L) (_ : ∃ h : v ≤ u, S (homOfLE h)), boolMap v
          = ⨆ (t : {v : L // ∃ h : v ≤ u, S (homOfLE h)}), boolMap t.1 := by
              rw [iSup_subtype']
        _ = boolMap (⨆ (t : {v : L // ∃ h : v ≤ u, S (homOfLE h)}), t.1) := (boolMap_iSup _).symm
        _ = boolMap (⨆ (v : L) (_ : ∃ h : v ≤ u, S (homOfLE h)), v) := by rw [iSup_subtype']
        _ = boolMap u := by rw [hS]
    let T : Sieve (boolMap u) := S.functorPushforward (boolMapFunctor L)
    have hT : T ∈ frameTopology (BoolCover L) (boolMap u) := by
      apply le_antisymm
      · exact iSup₂_le fun _ ⟨h, _⟩ ↦ h
      · calc boolMap u = ⨆ (v : L) (_ : ∃ h : v ≤ u, S (homOfLE h)), boolMap v := hsup.symm
          _ ≤ ⨆ (b : BoolCover L) (_ : ∃ h : b ≤ boolMap u, T (homOfLE h)), b := by
            refine iSup₂_le fun v ⟨hv, hvS⟩ ↦ ?_
            refine le_iSup₂_of_le (boolMap v) ⟨boolMap_mono hv, ?_⟩ le_rfl
            exact ⟨v, homOfLE hv, 𝟙 (boolMap v), hvS, (Category.id_comp _).symm⟩
    have hshG := (isSheaf_iff_isSheaf_of_type (frameTopology (BoolCover L)) G.obj).1
      G.property T hT
    let y : Presieve.FamilyOfElements G.obj T.arrows := fun {b} f hf ↦
      G.obj.map (hf.choose_spec.choose_spec.choose).op
        (x (hf.choose_spec.choose) hf.choose_spec.choose_spec.choose_spec.1)
    have hcomp_eq : ∀ {b₁ b₂ b₃ : BoolCover L} (p₁ : b₃ ⟶ b₂) (p₂ : b₂ ⟶ b₁) (p₃ : b₃ ⟶ b₁)
        (z : G.obj.obj (op b₁)),
        G.obj.map p₁.op (G.obj.map p₂.op z) = G.obj.map p₃.op z := by
      intro b₁ b₂ b₃ p₁ p₂ p₃ z
      rw [← ConcreteCategory.comp_apply, ← G.obj.map_comp]
      exact congrArg (fun φ ↦ G.obj.map φ z) (Subsingleton.elim _ _)
    have hy_eq : ∀ {b : BoolCover L} (f : b ⟶ boolMap u) (v : L) (hv : v ⟶ u) (g : b ⟶ boolMap v)
        (hvS : S hv) (hf : T.arrows f),
        y f hf = G.obj.map g.op (x hv hvS) := by
      intro b f v hv g hvS hf
      dsimp only [y]
      set v' := hf.choose
      set hv' := hf.choose_spec.choose
      set g' := hf.choose_spec.choose_spec.choose
      set hv'S := hf.choose_spec.choose_spec.choose_spec.1
      have hbg : b ≤ boolMap (v' ⊓ v) := by
        rw [boolMap_inf]
        exact le_inf (leOfHom g') (leOfHom g)
      have hcompat := hx (homOfLE (inf_le_left : v' ⊓ v ≤ v'))
        (homOfLE (inf_le_right : v' ⊓ v ≤ v)) hv'S hvS (Subsingleton.elim _ _)
      have h1 : G.obj.map (homOfLE hbg).op
          (G.obj.map ((boolMapFunctor L).map (homOfLE (inf_le_left : v' ⊓ v ≤ v'))).op (x hv' hv'S)) =
          G.obj.map (homOfLE hbg).op
          (G.obj.map ((boolMapFunctor L).map (homOfLE (inf_le_right : v' ⊓ v ≤ v))).op (x hv hvS)) :=
        congrArg (G.obj.map (homOfLE hbg).op) hcompat
      exact (hcomp_eq (homOfLE hbg) ((boolMapFunctor L).map (homOfLE inf_le_left)) g' (x hv' hv'S)).symm.trans
        (h1.trans (hcomp_eq (homOfLE hbg) ((boolMapFunctor L).map (homOfLE inf_le_right)) g (x hv hvS)))
    have hy_compat : y.Compatible := by
      intro b₁ b₂ z g₁ g₂ f₁ f₂ hf₁ hf₂ _
      have ⟨v₁, hv₁, a₁, hv₁S, _⟩ := hf₁
      have ⟨v₂, hv₂, a₂, hv₂S, _⟩ := hf₂
      rw [hy_eq f₁ v₁ hv₁ a₁ hv₁S hf₁, hy_eq f₂ v₂ hv₂ a₂ hv₂S hf₂]
      have hz : z ≤ boolMap (v₁ ⊓ v₂) := by
        rw [boolMap_inf]
        exact le_inf ((leOfHom g₁).trans (leOfHom a₁)) ((leOfHom g₂).trans (leOfHom a₂))
      have hcompat := hx (homOfLE (inf_le_left : v₁ ⊓ v₂ ≤ v₁))
        (homOfLE (inf_le_right : v₁ ⊓ v₂ ≤ v₂)) hv₁S hv₂S (Subsingleton.elim _ _)
      have h1 : G.obj.map (homOfLE hz).op
          (G.obj.map ((boolMapFunctor L).map (homOfLE (inf_le_left : v₁ ⊓ v₂ ≤ v₁))).op (x hv₁ hv₁S)) =
          G.obj.map (homOfLE hz).op
          (G.obj.map ((boolMapFunctor L).map (homOfLE (inf_le_right : v₁ ⊓ v₂ ≤ v₂))).op (x hv₂ hv₂S)) :=
        congrArg (G.obj.map (homOfLE hz).op) hcompat
      have hl := (hcomp_eq g₁ a₁ (g₁ ≫ a₁) (x hv₁ hv₁S)).trans
        (hcomp_eq (homOfLE hz) ((boolMapFunctor L).map (homOfLE inf_le_left)) (g₁ ≫ a₁) (x hv₁ hv₁S)).symm
      have hr := (hcomp_eq (homOfLE hz) ((boolMapFunctor L).map (homOfLE inf_le_right)) (g₂ ≫ a₂) (x hv₂ hv₂S)).trans
        (hcomp_eq g₂ a₂ (g₂ ≫ a₂) (x hv₂ hv₂S)).symm
      exact hl.trans (h1.trans hr)
    obtain ⟨t, ht, huniq⟩ := hshG y hy_compat
    refine ⟨t, fun v hv hvS ↦ ?_, fun t' ht' ↦ ?_⟩
    · have hpush : T.arrows ((boolMapFunctor L).map hv) :=
        ⟨v, hv, 𝟙 (boolMap v), hvS, (Category.id_comp _).symm⟩
      have h1 := ht ((boolMapFunctor L).map hv) hpush
      rw [hy_eq ((boolMapFunctor L).map hv) v hv (𝟙 (boolMap v)) hvS hpush] at h1
      change G.obj.map ((boolMapFunctor L).map hv).op t = G.obj.map (𝟙 (op (boolMap v))) (x hv hvS) at h1
      rw [G.obj.map_id] at h1
      exact h1
    · refine huniq t' fun b f hf ↦ ?_
      have ⟨v, hv, g, hvS, _⟩ := hf
      rw [hy_eq f v hv g hvS hf, ← ht' hv hvS]
      exact (hcomp_eq g ((boolMapFunctor L).map hv) f t').symm

/-- Representable sheaf `y_L(u)` on a frame `(L, frameTopology L)` is indeed a sheaf. -/
theorem isSheaf_yoneda_frameTopology {L : Type u} [Order.Frame L] (u : L) :
    Presheaf.IsSheaf (frameTopology L) (yoneda.obj u) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro v S hS x _
  have hle : v ≤ u := by
    calc v = ⨆ (w : L) (_ : ∃ h : w ≤ v, S (homOfLE h)), w := hS.symm
      _ ≤ u := iSup₂_le fun w ⟨hw, hwS⟩ ↦ leOfHom (x (homOfLE hw) hwS)
  refine ⟨homOfLE hle, fun {w} _ _ ↦ Subsingleton.elim (α := w ⟶ u) _ _,
    fun _ _ ↦ Subsingleton.elim (α := v ⟶ u) _ _⟩

/-- The representable sheaf `y_L(u) : Sheaf (frameTopology L) (Type u)`. -/
@[expose] def frameRepSheaf {L : Type u} [Order.Frame L] (u : L) : Sheaf (frameTopology L) (Type u) :=
  ⟨yoneda.obj u, isSheaf_yoneda_frameTopology u⟩

/-- The pullback `(boolMapFunctor L).sheafPullback` sends representable sheaves `y_L(u)` to
`y_B(boolMap u)`. -/
def sheafPullback_frameRepSheaf_iso (u : L) :
    ((boolMapFunctor L).sheafPullback (Type u) (frameTopology L) (frameTopology (BoolCover L))).obj
        (frameRepSheaf u) ≅
      frameRepSheaf (boolMap u) := by
  let adj := (boolMapFunctor L).sheafAdjunctionContinuous (Type u)
    (frameTopology L) (frameTopology (BoolCover L))
  let Φ := (boolMapFunctor L).sheafPullback (Type u)
    (frameTopology L) (frameTopology (BoolCover L))
  let toPush : frameRepSheaf u ⟶
      ((boolMapFunctor L).sheafPushforwardContinuous (Type u)
        (frameTopology L) (frameTopology (BoolCover L))).obj (frameRepSheaf (boolMap u)) :=
    ⟨{ app := fun v ↦ TypeCat.ofHom fun h ↦ (boolMapFunctor L).map h
       naturality := fun _ _ _ ↦ by
         apply ConcreteCategory.hom_ext; intro _
         exact Subsingleton.elim (α := _ ⟶ boolMap u) _ _ }⟩
  let hHom : Φ.obj (frameRepSheaf u) ⟶ frameRepSheaf (boolMap u) :=
    (adj.homEquiv (frameRepSheaf u) (frameRepSheaf (boolMap u))).symm toPush
  let x₀ : (Φ.obj (frameRepSheaf u)).obj.obj (op (boolMap u)) :=
    (adj.unit.app (frameRepSheaf u)).hom.app (op u) (𝟙 u)
  let hInv : frameRepSheaf (boolMap u) ⟶ Φ.obj (frameRepSheaf u) :=
    ⟨CategoryTheory.yonedaEquiv.symm x₀⟩
  refine { hom := hHom, inv := hInv, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply (adj.homEquiv (frameRepSheaf u) (Φ.obj (frameRepSheaf u))).injective
    apply Sheaf.hom_ext; apply NatTrans.ext; funext v; apply ConcreteCategory.hom_ext; intro h
    have h1 := adj.homEquiv_naturality_right_symm toPush hInv
    have h2 : adj.homEquiv _ _ (hHom ≫ hInv) =
        toPush ≫ ((boolMapFunctor L).sheafPushforwardContinuous _ _ _).map hInv := by
      rw [← h1, Equiv.apply_symm_apply]
    have h3 : adj.homEquiv _ _ (𝟙 (Φ.obj (frameRepSheaf u))) = adj.unit.app (frameRepSheaf u) := by
      rw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    rw [h2, h3]
    let h' : v.unop ⟶ u := h
    have hnat := ConcreteCategory.congr_hom
      ((adj.unit.app (frameRepSheaf u)).hom.naturality h'.op) (𝟙 u)
    change ((adj.unit.app (frameRepSheaf u)).hom.app v) ((yoneda.obj u).map h'.op (𝟙 u)) =
      (Φ.obj (frameRepSheaf u)).obj.map ((boolMapFunctor L).map h').op x₀ at hnat
    have hid : (yoneda.obj u).map h'.op (𝟙 u) = h' := Category.comp_id h'
    rw [hid] at hnat
    exact hnat.symm
  · apply Sheaf.hom_ext; apply NatTrans.ext; funext b; apply ConcreteCategory.hom_ext; intro _
    exact Subsingleton.elim (α := b.unop ⟶ boolMap u) _ _

instance preservesFiniteLimits_boolMap_sheafPullback :
    PreservesFiniteLimits ((boolMapFunctor L).sheafPullback (Type u)
      (frameTopology L) (frameTopology (BoolCover L))) :=
  Functor.sheafPullbackConstruction.preservesFiniteLimits _ _ _ _

/-- `boolMapFunctor.sheafPullback` reflects epimorphisms (hence is conservative on monomorphisms). -/
theorem epi_of_epi_boolMap_sheafPullback {F G : Sheaf (frameTopology L) (Type u)} (f : F ⟶ G)
    (hf : Epi (((boolMapFunctor L).sheafPullback (Type u) (frameTopology L)
      (frameTopology (BoolCover L))).map f)) : Epi f := by
  let Φ := (boolMapFunctor L).sheafPullback (Type u) (frameTopology L)
    (frameTopology (BoolCover L))
  let data := (Sheaf.locallySurjective (frameTopology L) (Type u)).factorizationData
    (Sheaf.locallyInjective (frameTopology L) (Type u)) f
  let : Sheaf.IsLocallySurjective data.i := data.hi
  let : Sheaf.IsLocallyInjective data.p := data.hp
  let : Epi data.i := Sheaf.epi_of_isLocallySurjective data.i
  let : Mono data.p := Sheaf.mono_of_isLocallyInjective data.p
  have hEpiP : Epi (Φ.map data.p) := by
    have hfac : Φ.map data.i ≫ Φ.map data.p = Φ.map f := by rw [← Φ.map_comp, data.fac]
    exact epi_of_epi_fac hfac
  have hIsoP : IsIso (Φ.map data.p) := isIso_of_mono_of_epi (Φ.map data.p)
  have hMonoP : Mono data.p.hom := inferInstanceAs (Mono ((sheafToPresheaf _ _).map data.p))
  have hInjP (w : Lᵒᵖ) : Function.Injective (data.p.hom.app w) :=
    (mono_iff_injective _).1 (inferInstanceAs (Mono (data.p.hom.app w)))
  have hSurjP : ∀ (u : L) (x : G.obj.obj (op u)), ∃ y : data.Z.obj.obj (op u),
      data.p.hom.app (op u) y = x := by
    intro u x
    let v : L := ⨆ (w : L) (_ : ∃ h : w ≤ u,
      ∃ y : data.Z.obj.obj (op w), data.p.hom.app (op w) y = G.obj.map (homOfLE h).op x), w
    have hvu : v ≤ u := iSup₂_le fun _ ⟨h, _⟩ ↦ h
    have hv_mem : ∃ y : data.Z.obj.obj (op v), data.p.hom.app (op v) y = G.obj.map (homOfLE hvu).op x := by
      let S : Sieve v :=
        { arrows := fun w h ↦ ∃ y : data.Z.obj.obj (op w),
            data.p.hom.app (op w) y = G.obj.map (homOfLE ((leOfHom h).trans hvu)).op x
          downward_closed := fun {w₁ w₂} {h} ⟨y, hy⟩ k ↦
            ⟨data.Z.obj.map k.op y, by
              have hnat := ConcreteCategory.congr_hom (data.p.hom.naturality k.op) y
              rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
              rw [hnat, hy, ← ConcreteCategory.comp_apply, ← G.obj.map_comp]
              rfl⟩ }
      have hS : S ∈ frameTopology L v := by
        apply le_antisymm
        · exact iSup₂_le fun _ ⟨h, _⟩ ↦ h
        · refine iSup₂_le fun w ⟨hw, hwex⟩ ↦ ?_
          have hwv : w ≤ v := le_iSup₂_of_le w ⟨hw, hwex⟩ le_rfl
          exact le_iSup₂_of_le w ⟨hwv, hwex⟩ le_rfl
      have hshZ := (isSheaf_iff_isSheaf_of_type (frameTopology L) data.Z.obj).1
        data.Z.property S hS
      let fam : Presieve.FamilyOfElements data.Z.obj S.arrows := fun {_} _ hf ↦ hf.choose
      have hcompat : fam.Compatible := by
        intro w₁ w₂ z g₁ g₂ f₁ f₂ hf₁ hf₂ _
        apply hInjP (op z)
        have h1 := ConcreteCategory.congr_hom (data.p.hom.naturality g₁.op) (fam f₁ hf₁)
        have h2 := ConcreteCategory.congr_hom (data.p.hom.naturality g₂.op) (fam f₂ hf₂)
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1 h2
        rw [h1, h2, hf₁.choose_spec, hf₂.choose_spec, ← ConcreteCategory.comp_apply,
          ← ConcreteCategory.comp_apply, ← G.obj.map_comp, ← G.obj.map_comp]
        rfl
      obtain ⟨y, hy, -⟩ := hshZ fam hcompat
      refine ⟨y, ?_⟩
      have hshG := (isSheaf_iff_isSheaf_of_type (frameTopology L) G.obj).1
        G.property S hS
      apply hshG.isSeparatedFor.ext
      intro w fw hfw
      have hnat := ConcreteCategory.congr_hom (data.p.hom.naturality fw.op) y
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
      rw [← hnat, hy fw hfw, hfw.choose_spec, ← ConcreteCategory.comp_apply, ← G.obj.map_comp]
      rfl
    obtain ⟨yv, hyv⟩ := hv_mem
    let mx : frameRepSheaf u ⟶ G := ⟨CategoryTheory.yonedaEquiv.symm x⟩
    let my : frameRepSheaf v ⟶ data.Z := ⟨CategoryTheory.yonedaEquiv.symm yv⟩
    let incl : frameRepSheaf v ⟶ frameRepSheaf u := ⟨yoneda.map (homOfLE hvu)⟩
    have hsq_pb : incl ≫ mx = my ≫ data.p := by
      apply Sheaf.hom_ext; apply NatTrans.ext; funext w; apply ConcreteCategory.hom_ext; intro h
      have hnat := ConcreteCategory.congr_hom (data.p.hom.naturality h.op) yv
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
      change G.obj.map (h ≫ homOfLE hvu).op x = data.p.hom.app w (data.Z.obj.map h.op yv)
      rw [hnat, hyv, ← ConcreteCategory.comp_apply, ← G.obj.map_comp]
      rfl
    have hpb : IsPullback incl my mx data.p := by
      refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk incl my hsq_pb) fun s ↦ ?_)
      have hcomm : s.fst.hom ≫ mx.hom = s.snd.hom ≫ data.p.hom :=
        congrArg ((sheafToPresheaf (frameTopology L) (Type u)).map) s.condition
      have hle_map : ∀ (w : L) (t : s.pt.obj.obj (op w)), w ≤ v := by
        intro w t
        have hwt : w ≤ u := leOfHom (s.fst.hom.app (op w) t)
        have h1 : data.p.hom.app (op w) (s.snd.hom.app (op w) t) =
            G.obj.map (homOfLE hwt).op x := by
          have hc := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op w)) t
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hc
          exact hc.symm
        exact le_iSup₂_of_le w ⟨hwt, s.snd.hom.app (op w) t, h1⟩ le_rfl
      let lift : s.pt ⟶ frameRepSheaf v :=
        ⟨{ app := fun w ↦ TypeCat.ofHom fun t ↦ homOfLE (hle_map w.unop t)
           naturality := fun _ _ _ ↦ by
             apply ConcreteCategory.hom_ext; intro _
             exact Subsingleton.elim (α := _ ⟶ v) _ _ }⟩
      refine ⟨lift, ?_, ?_, ?_⟩
      · apply Sheaf.hom_ext; apply NatTrans.ext; funext w; apply ConcreteCategory.hom_ext; intro _
        exact Subsingleton.elim (α := w.unop ⟶ u) _ _
      · apply Sheaf.hom_ext; apply NatTrans.ext; funext w; apply ConcreteCategory.hom_ext; intro t
        apply hInjP w
        have hc := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm w) t
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hc
        change data.p.hom.app w (data.Z.obj.map (homOfLE (hle_map w.unop t)).op yv) = _
        have hnat := ConcreteCategory.congr_hom (data.p.hom.naturality (homOfLE (hle_map w.unop t)).op) yv
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
        rw [hnat, hyv, ← ConcreteCategory.comp_apply, ← G.obj.map_comp]
        exact hc
      · intro m _ _
        apply Sheaf.hom_ext; apply NatTrans.ext; funext w; apply ConcreteCategory.hom_ext; intro _
        exact Subsingleton.elim (α := w.unop ⟶ v) _ _
    have hpbΦ : IsPullback (Φ.map incl) (Φ.map my) (Φ.map mx) (Φ.map data.p) := hpb.map Φ
    have hIsoIncl : IsIso (Φ.map incl) := by
      let inv_incl : Φ.obj (frameRepSheaf u) ⟶ Φ.obj (frameRepSheaf v) :=
        hpbΦ.lift (𝟙 _) (Φ.map mx ≫ inv (Φ.map data.p)) (by simp)
      refine ⟨inv_incl, ?_, hpbΦ.lift_fst _ _ _⟩
      apply hpbΦ.hom_ext
      · rw [Category.assoc, hpbΦ.lift_fst, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, hpbΦ.lift_snd, ← Category.assoc, hpbΦ.w, Category.assoc,
          IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    let e_v := sheafPullback_frameRepSheaf_iso L v
    let e_u := sheafPullback_frameRepSheaf_iso L u
    let j : frameRepSheaf (boolMap v) ⟶ frameRepSheaf (boolMap u) :=
      e_v.inv ≫ Φ.map incl ≫ e_u.hom
    have : IsIso j := inferInstance
    let inv_j := inv j
    have hbu : boolMap u ≤ boolMap v :=
      leOfHom (inv_j.hom.app (op (boolMap u)) (𝟙 (boolMap u)))
    have huv : u ≤ v := le_of_boolMap_le hbu
    have huv_eq : v = u := le_antisymm hvu huv
    refine ⟨data.Z.obj.map (eqToHom huv_eq.symm).op yv, ?_⟩
    have hnat := ConcreteCategory.congr_hom (data.p.hom.naturality (eqToHom huv_eq.symm).op) yv
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
    rw [hnat, hyv, ← ConcreteCategory.comp_apply, ← G.obj.map_comp]
    have hcomp : ((homOfLE hvu).op ≫ (eqToHom huv_eq.symm).op) = 𝟙 (op u) := Subsingleton.elim _ _
    rw [hcomp, G.obj.map_id]
    rfl
  have hIsoP_L : IsIso data.p := by
    have : ∀ u, IsIso (data.p.hom.app u) := fun u ↦ by
      rw [CategoryTheory.isIso_iff_bijective]
      exact ⟨hInjP u, hSurjP u.unop⟩
    have : IsIso ((sheafToPresheaf (frameTopology L) (Type u)).map data.p) :=
      NatIso.isIso_of_isIso_app data.p.hom
    exact isIso_of_reflects_iso data.p (sheafToPresheaf (frameTopology L) (Type u))
  rw [← data.fac]
  infer_instance

end BooleanCover

/-! ### Section 4: Composite Boolean localization functor on `(P, K)` -/

section CompositeLocalization

variable {P : Type u} [PartialOrder P] (K : GrothendieckTopology P)

/-- Target complete Boolean algebra for a small poset site `(P, K)`. -/
abbrev BoolTarget : Type u := BoolCover (ClosedDownset K)

/-- Canonical topology on `BoolTarget K`. -/
abbrev boolTopology : GrothendieckTopology (BoolTarget K) := frameTopology (BoolTarget K)

/-- Left-exact, colimit-preserving Boolean localization functor
`boolLoc K : (Pᵒᵖ ⥤ Type u) ⥤ Sheaf (boolTopology K) (Type u)`. -/
@[expose] def boolLoc : (Pᵒᵖ ⥤ Type u) ⥤ Sheaf (boolTopology K) (Type u) :=
  presheafToSheaf K (Type u) ⋙
    (closedDownsetSheafEquiv K).functor ⋙
    (boolMapFunctor (ClosedDownset K)).sheafPullback (Type u)
      (frameTopology (ClosedDownset K)) (boolTopology K)

/-- Right adjoint to `boolLoc K`. -/
def boolLocRight : Sheaf (boolTopology K) (Type u) ⥤ (Pᵒᵖ ⥤ Type u) :=
  (boolMapFunctor (ClosedDownset K)).sheafPushforwardContinuous (Type u)
      (frameTopology (ClosedDownset K)) (boolTopology K) ⋙
    (closedDownsetSheafEquiv K).inverse ⋙
    sheafToPresheaf K (Type u)

/-- Adjunction `boolLoc K ⊣ boolLocRight K`. -/
def boolLocAdjunction : boolLoc K ⊣ boolLocRight K :=
  (sheafificationAdjunction K (Type u)).comp
    ((closedDownsetSheafEquiv K).toAdjunction.comp
      ((boolMapFunctor (ClosedDownset K)).sheafAdjunctionContinuous (Type u)
        (frameTopology (ClosedDownset K)) (boolTopology K)))

instance : (boolLoc K).IsLeftAdjoint := (boolLocAdjunction K).isLeftAdjoint

instance : PreservesColimits (boolLoc K) := (boolLocAdjunction K).leftAdjoint_preservesColimits

instance : PreservesFiniteLimits (boolLoc K) := by
  dsimp only [boolLoc]
  exact comp_preservesFiniteLimits _ _

/-- `boolLoc K` preserves and reflects local surjections (detected as epimorphisms in
`Sheaf (boolTopology K) (Type u)`). -/
theorem isLocallySurjective_iff_epi_boolLoc {F G : Pᵒᵖ ⥤ Type u} (f : F ⟶ G) :
    Presheaf.IsLocallySurjective K f ↔ Epi ((boolLoc K).map f) := by
  constructor
  · intro hf
    have h1 : Sheaf.IsLocallySurjective ((presheafToSheaf K (Type u)).map f) :=
      (Presheaf.isLocallySurjective_presheafToSheaf_map_iff K f).2 hf
    have : Epi ((presheafToSheaf K (Type u)).map f) := Sheaf.epi_of_isLocallySurjective _
    let L := (closedDownsetSheafEquiv K).functor ⋙
      (boolMapFunctor (ClosedDownset K)).sheafPullback (Type u)
        (frameTopology (ClosedDownset K)) (boolTopology K)
    let : L.IsLeftAdjoint :=
      ((closedDownsetSheafEquiv K).toAdjunction.comp
        ((boolMapFunctor (ClosedDownset K)).sheafAdjunctionContinuous (Type u)
          (frameTopology (ClosedDownset K)) (boolTopology K))).isLeftAdjoint
    exact L.map_epi ((presheafToSheaf K (Type u)).map f)
  · intro hf
    have h1 : Epi ((closedDownsetSheafEquiv K).functor.map ((presheafToSheaf K (Type u)).map f)) :=
      epi_of_epi_boolMap_sheafPullback (ClosedDownset K) _ hf
    have h2 : Epi ((presheafToSheaf K (Type u)).map f) :=
      (closedDownsetSheafEquiv K).functor.epi_of_epi_map h1
    have h3 : Sheaf.IsLocallySurjective ((presheafToSheaf K (Type u)).map f) :=
      (Sheaf.isLocallySurjective_iff_epi' (A := Type u) ((presheafToSheaf K (Type u)).map f)).2 h2
    exact (Presheaf.isLocallySurjective_presheafToSheaf_map_iff K f).1 h3

/-- Swapping `Qᵒᵖ` and `SimplexCategoryᵒᵖ` as an equivalence of categories. -/
@[expose] def presheafSSetEquiv (Q : Type u) [SmallCategory Q] :
    (Qᵒᵖ ⥤ SSet.{u}) ≌ SimplicialObject (Qᵒᵖ ⥤ Type u) where
  functor :=
    { obj F := F.flip
      map α := { app n := { app c := (α.app c).app n
                            naturality _ _ g := congrArg (fun φ ↦ φ.app n) (α.naturality g) }
                 naturality _ _ θ := by
                   apply NatTrans.ext; funext c; exact (α.app c).naturality θ } }
  inverse :=
    { obj X := X.flip
      map α := { app c := { app n := (α.app n).app c
                            naturality _ _ θ := congrArg (fun φ ↦ φ.app c) (α.naturality θ) }
                 naturality _ _ g := by
                   apply NatTrans.ext; funext n; exact (α.app n).naturality g } }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp; rfl)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by simp; rfl)

/-- Degreewise simplicial Boolean localization functor
`(Pᵒᵖ ⥤ SSet.{u}) ⥤ SimplicialObject (Sheaf (boolTopology K) (Type u))`. -/
@[expose] def boolLocSimplicial :
    (Pᵒᵖ ⥤ SSet.{u}) ⥤ SimplicialObject (Sheaf (boolTopology K) (Type u)) :=
  (presheafSSetEquiv P).functor ⋙ (Functor.whiskeringRight _ _ _).obj (boolLoc K)

/-- Forgetful embedding `SimplicialObject (Sheaf (frameTopology B) (Type u)) ⥤ (Bᵒᵖ ⥤ SSet.{u})`
for any complete Boolean algebra `B`. -/
@[expose] def sShvToPSh (B : Type u) [CompleteBooleanAlgebra B] :
    SimplicialObject (Sheaf (frameTopology B) (Type u)) ⥤ (Bᵒᵖ ⥤ SSet.{u}) :=
  (Functor.whiskeringRight _ _ _).obj (sheafToPresheaf (frameTopology B) (Type u)) ⋙
    (presheafSSetEquiv B).inverse

/-- Right adjoint to `boolLocSimplicial K` (via `boolLocRight K`). -/
def boolLocSimplicialRight :
    SimplicialObject (Sheaf (boolTopology K) (Type u)) ⥤ (Pᵒᵖ ⥤ SSet.{u}) :=
  (Functor.whiskeringRight _ _ _).obj (boolLocRight K) ⋙ (presheafSSetEquiv P).inverse

/-- Adjunction `boolLocSimplicial K ⊣ boolLocSimplicialRight K`. -/
def boolLocSimplicialAdjunction : boolLocSimplicial K ⊣ boolLocSimplicialRight K :=
  (presheafSSetEquiv P).toAdjunction.comp
    (Adjunction.whiskerRight SimplexCategoryᵒᵖ (boolLocAdjunction K))

instance : (boolLocSimplicial K).IsLeftAdjoint :=
  (boolLocSimplicialAdjunction K).isLeftAdjoint

instance : PreservesColimits (boolLocSimplicial K) :=
  (boolLocSimplicialAdjunction K).leftAdjoint_preservesColimits

instance : PreservesFiniteLimits (boolLocSimplicial K) := by
  dsimp only [boolLocSimplicial]
  have : PreservesFiniteLimits ((Functor.whiskeringRight SimplexCategoryᵒᵖ (Pᵒᵖ ⥤ Type u)
      (Sheaf (boolTopology K) (Type u))).obj (boolLoc K)) := by
    refine ⟨fun J _ _ ↦ ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
    apply evaluationJointlyReflectsLimits
    intro n
    exact isLimitOfPreserves (boolLoc K) (isLimitOfPreserves ((evaluation _ _).obj n) hc)
  exact comp_preservesFiniteLimits _ _

instance (B : Type u) [CompleteBooleanAlgebra B] : PreservesLimits (sShvToPSh B) := by
  dsimp only [sShvToPSh]
  have : PreservesLimits ((Functor.whiskeringRight SimplexCategoryᵒᵖ
      (Sheaf (frameTopology B) (Type u)) (Bᵒᵖ ⥤ Type u)).obj
      (sheafToPresheaf (frameTopology B) (Type u))) :=
    { preservesLimitsOfShape := fun {J} _ ↦ ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨by
        apply evaluationJointlyReflectsLimits
        intro n
        exact isLimitOfPreserves (sheafToPresheaf (frameTopology B) (Type u))
          (isLimitOfPreserves ((evaluation _ _).obj n) hc)⟩⟩⟩ }
  exact comp_preservesLimits _ _

end CompositeLocalization

end

end HigherToposTheory.LocalModelStructure
