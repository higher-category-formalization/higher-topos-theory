module

public import HigherToposTheory.Chapter1.RepleteEnrichedChunks
public import HigherToposTheory.Chapter1.EnrichedDiagramMorphismClasses
public import HigherToposTheory.Chapter1.EnrichedModelCategories
public import HigherToposTheory.Chapter1.CombinatorialModelCategory
public import Mathlib.CategoryTheory.WithTerminal.FinCategory
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Small simultaneous chunks

[HTT Lemma A.3.4.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=908),
April 9, 2017, printed pp. 890–891. Let `S` be an excellent model category, `A` a
combinatorial `S`-enriched model category, `{C α}` a small collection of small cofibrant
`S`-enriched categories and `U ⊆ A` a small full subcategory. Then there is a small full
subcategory `V ⊇ U` which is a `C α`-chunk for every `α`, with the same essential image as `U`
in `hA`.

The printed proof chooses enriched functorial factorizations on `A^{C α}` (for the projective
model structure, and with `[0]_S` among the `C α`), and closes `U` under them by a
transfinite sequence `U_β`, `β < κ`, where `κ` is a regular cardinal such that each `C α` is
`κ`-small. The factorizations are the content of Example A.3.4.4 (`A` is a chunk of itself, by
the small object argument), applied to `A` and to each `A^{C α}`. That example is
`EnrichedModel.isChunk_top`.

* `exists_small_closure`: a small set closed under a monotone operation of arity `< κ` which
  preserves small sets; the transfinite sequence of the printed proof, indexed by `κ.ord`.
* `small_families`, `small_enrichedFunctors`: the finite families and the diagrams with values
  in a small set form small sets, so each stage is small.
* `FanFactorization.restrictOfMem`, `CofanFactorization.restrictOfMem`: an enriched functorial
  factorization restricts to a full subcategory containing its middle objects.
* `exists_simultaneousChunk`: the printed proof, given the factorizations on `A` and on each
  `A^{C α}` (Example A.3.4.4 for these categories). The objects produced are weakly equivalent
  to objects of `U`, since the factorizations have a weak equivalence to or from the source.
  `exists_smallChunk` is the case of `[0]_S` alone.

The version with the projective model structures on the `A^{C α}` is
`EnrichedModel.exists_diagramChunks`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra Cardinal

universe w u a b i

namespace HigherToposTheory.EnrichedChunk

noncomputable section

/-! ### Closure under operations of bounded arity -/

section Closure

variable {A : Type a}

/-- The stages `U_β` of the printed proof: `U_β` is `U` together with the objects produced from
the union of the earlier stages. -/
private def closureStage (U : Set A) (G : Set A → Set A) : Ordinal.{w} → Set A
  | β => U ∪ G (⋃ γ : Set.Iio β, closureStage U G γ.1)
termination_by β => β
decreasing_by exact γ.2

private theorem closureStage_eq (U : Set A) (G : Set A → Set A) (β : Ordinal.{w}) :
    closureStage U G β = U ∪ G (⋃ γ : Set.Iio β, closureStage U G γ.1) := by
  rw [closureStage]

/-- A small set is contained in a small set closed under a monotone operation `G` of arity
`< κ` (each object of `G W` comes from fewer than `κ` objects of `W`) which preserves small
sets. Moreover the closure lies in every set containing `U` that is closed under `G`. -/
theorem exists_small_closure (G : Set A → Set A) (hG : Monotone G) {κ : Cardinal.{w}}
    (hκ : κ.IsRegular) (hsmall : ∀ W : Set A, Small.{w} W → Small.{w} (G W))
    (hbound : ∀ W : Set A, ∀ Y ∈ G W, ∃ (K : Type w) (s : K → A),
      #K < κ ∧ Set.range s ⊆ W ∧ Y ∈ G (Set.range s))
    (U : Set A) [Small.{w} U] (P : Set A) (hUP : U ⊆ P) (hGP : ∀ W ⊆ P, G W ⊆ P) :
    ∃ V : Set A, U ⊆ V ∧ Small.{w} V ∧ G V ⊆ V ∧ V ⊆ P := by
  let st := closureStage U G
  have hst (β : Ordinal.{w}) : st β = U ∪ G (⋃ γ : Set.Iio β, st γ.1) := closureStage_eq U G β
  have hsm (β : Ordinal.{w}) : Small.{w} (st β) := by
    induction β using WellFoundedLT.induction with
    | _ β ih =>
      rw [hst]
      have : ∀ γ : Set.Iio β, Small.{w} (st γ.1) := fun γ ↦ ih γ.1 γ.2
      have := hsmall _ (small_iUnion (fun γ : Set.Iio β ↦ st γ.1))
      infer_instance
  have hP (β : Ordinal.{w}) : st β ⊆ P := by
    induction β using WellFoundedLT.induction with
    | _ β ih =>
      rw [hst]
      exact Set.union_subset hUP (hGP _ (Set.iUnion_subset fun γ ↦ ih γ.1 γ.2))
  refine ⟨⋃ β : Set.Iio κ.ord, st β.1, ?_, small_iUnion _, ?_,
    Set.iUnion_subset fun β ↦ hP β.1⟩
  · intro Y hY
    refine Set.mem_iUnion.2 ⟨⟨0, hκ.ord_pos⟩, ?_⟩
    rw [hst]
    exact Or.inl hY
  · intro Y hY
    obtain ⟨K, s, hK, hs, hY'⟩ := hbound _ Y hY
    choose b hb using fun k ↦ Set.mem_iUnion.1 (hs ⟨k, rfl⟩)
    have hβ : ⨆ k, (b k).1 + 1 < κ.ord :=
      Ordinal.iSup_add_one_lt_of_lt_cof (by rw [hκ.cof_ord]; exact hK) (fun k ↦ (b k).2)
    refine Set.mem_iUnion.2 ⟨⟨_, hβ⟩, ?_⟩
    rw [hst]
    refine Or.inr (hG ?_ hY')
    rintro _ ⟨k, rfl⟩
    exact Set.mem_iUnion.2 ⟨⟨(b k).1, Ordinal.lt_iSup_add_one _ k⟩, hb k⟩

end Closure

/-! ### Small sets of diagrams -/

section Small

/-- The functors from a small category to a locally small category with values in a small set
of objects form a small set. -/
theorem small_families {B : Type b} [Category.{w} B] (P : ObjectProperty B)
    [Small.{w} (Subtype P)] (J : Type i) [Category.{i} J] [Small.{w} J]
    [∀ j k : J, Small.{w} (j ⟶ k)] :
    Small.{w} (ObjectProperty.FullSubcategory (fun D : J ⥤ B ↦ ∀ j, P (D.obj j))) := by
  let T := {p : (Σ o : J → Subtype P, ∀ j k : J, (j ⟶ k) → ((o j).1 ⟶ (o k).1)) //
    (∀ j, p.2 j j (𝟙 j) = 𝟙 _) ∧
      ∀ (j k l : J) (f : j ⟶ k) (g : k ⟶ l), p.2 j l (f ≫ g) = p.2 j k f ≫ p.2 k l g}
  let F : T → ObjectProperty.FullSubcategory (fun D : J ⥤ B ↦ ∀ j, P (D.obj j)) := fun p ↦
    ⟨{ obj j := (p.1.1 j).1
       map f := p.1.2 _ _ f
       map_id := p.2.1
       map_comp f g := p.2.2 _ _ _ f g }, fun j ↦ (p.1.1 j).2⟩
  refine small_of_surjective (f := F) fun D ↦ ?_
  exact ⟨⟨⟨fun j ↦ ⟨D.obj.obj j, D.property j⟩, fun _ _ f ↦ D.obj.map f⟩,
    D.obj.map_id, fun _ _ _ ↦ D.obj.map_comp⟩, rfl⟩

/-- The enriched functors from a small enriched category with values in a small set of objects
form a small set. -/
theorem small_enrichedFunctors {V : Type u} [Category.{w} V] [MonoidalCategory V]
    (C : Type w) [EnrichedCategory V C] {B : Type b} [EnrichedCategory V B]
    (P : B → Prop) [Small.{w} (Subtype P)] :
    Small.{w} {F : EnrichedFunctor V C B // ∀ x, P (F.obj x)} := by
  let T := {p : (Σ o : C → Subtype P, ∀ x y : C, (x ⟶[V] y) ⟶ ((o x).1 ⟶[V] (o y).1)) //
    (∀ x, eId V x ≫ p.2 x x = eId V (p.1 x).1) ∧
      ∀ x y z : C, eComp V x y z ≫ p.2 x z = (p.2 x y ⊗ₘ p.2 y z) ≫ eComp V _ _ _}
  let F : T → {F : EnrichedFunctor V C B // ∀ x, P (F.obj x)} := fun p ↦
    ⟨{ obj x := (p.1.1 x).1
       map := p.1.2
       map_id := p.2.1
       map_comp := p.2.2 }, fun x ↦ (p.1.1 x).2⟩
  refine small_of_surjective (f := F) fun G ↦ ?_
  exact ⟨⟨⟨fun x ↦ ⟨G.1.obj x, G.2 x⟩, G.1.map⟩, G.1.map_id, G.1.map_comp⟩, rfl⟩

end Small

/-! ### Restriction to a full subcategory containing the middle objects -/

section Restriction

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] [HasLimitsOfSize.{0, 0} V]
  {A : Type a} [Category.{b} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]

/-- A factorization of the product maps of `P`-families restricts to a smaller full subcategory
`R` which contains the middle objects of the `R`-families. -/
def FanFactorization.restrictOfMem {P R : ObjectProperty A} {n : ℕ}
    (F : FanFactorization V P n) (h : R ≤ P)
    (hmem : ∀ D : Families R (FanShape n), R (F.middle.obj (includeFamily h D))) :
    FanFactorization V R n where
  middle := restrictFunctor V h F.middle
  middle_mem := hmem
  left := F.left.restrict V h
  right i := (F.right i).restrict V h
  factors D i := F.factors (includeFamily h D) i
  trivialCofibration D := F.trivialCofibration (includeFamily h D)
  fibration D := F.fibration (includeFamily h D)

/-- A factorization of the coproduct maps of `P`-families restricts to a smaller full
subcategory `R` which contains the middle objects of the `R`-families. -/
def CofanFactorization.restrictOfMem {P R : ObjectProperty A} {n : ℕ}
    (F : CofanFactorization V P n) (h : R ≤ P)
    (hmem : ∀ D : Families R (CofanShape n), R (F.middle.obj (includeFamily h D))) :
    CofanFactorization V R n where
  middle := restrictFunctor V h F.middle
  middle_mem := hmem
  left i := (F.left i).restrict V h
  right := F.right.restrict V h
  factors D i := F.factors (includeFamily h D) i
  cofibration D := F.cofibration (includeFamily h D)
  trivialFibration D := F.trivialFibration (includeFamily h D)

end Restriction

/-! ### The printed proof of Lemma A.3.4.15 -/

section Simultaneous

open EnrichedFunctorCategory

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [HasLimitsOfSize.{0, 0} S]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]

/-- The regular cardinal of the printed proof: every `C α` is `κ`-small, and `κ` is
regular, hence infinite, so that finite families are `κ`-small as well. -/
private theorem exists_regular_bound {ι : Type i} [Small.{w} ι] (C : ι → Type w) :
    ∃ κ : Cardinal.{w}, κ.IsRegular ∧ ∀ α, #(C α) < κ := by
  let c : Cardinal.{w} := max ℵ₀ (⨆ α, #(C α))
  refine ⟨Order.succ c, isRegular_succ (le_max_left _ _), fun α ↦ Order.lt_succ_of_le ?_⟩
  exact (le_ciSup (Cardinal.bddAbove_of_small (s := Set.range fun α ↦ #(C α))) α).trans
    (le_max_right _ _)

/-- **HTT Lemma A.3.4.15**, from enriched functorial factorizations on `A` and on each `A^{C α}`
(Example A.3.4.4 for these categories). Every small full subcategory `U ⊆ A` is contained in a
small full subcategory `V` which is a chunk of `A` and whose diagrams `C α → V` form a chunk of
`A^{C α}`, and every object of `V` is weakly equivalent to an object of `U`. The model
structures on the `A^{C α}` only need componentwise weak equivalences, and any enrichment of
`A^{C α}` can be used (in the application it is the enrichment `diagramEnrichedOrdinaryCategory`
by enriched natural transformations). -/
theorem exists_simultaneousChunk (hA : IsChunk S (⊤ : ObjectProperty A))
    {ι : Type i} [Small.{w} ι] (C : ι → Type w) [∀ α, EnrichedCategory S (C α)]
    [∀ α, EnrichedOrdinaryCategory S (EnrichedFunctorCategory S (C α) A)]
    [∀ α, ModelCategory (EnrichedFunctorCategory S (C α) A)]
    (hC : ∀ α, IsChunk S (⊤ : ObjectProperty (EnrichedFunctorCategory S (C α) A)))
    (hw : ∀ α, weakEquivalences (EnrichedFunctorCategory S (C α) A) ≤
      EnrichedFunctorCategory.diagramWeakEquivalences)
    (U : ObjectProperty A) [ObjectProperty.Small.{w} U] :
    ∃ V : ObjectProperty A, U ≤ V ∧ ObjectProperty.Small.{w} V ∧ IsChunk S V ∧
      (∀ α, IsChunk S (fun F : EnrichedFunctorCategory S (C α) A ↦
        ∀ x, V (F.toEnrichedFunctor.obj x))) ∧
      ∀ Y, V Y → ∃ X, U X ∧
        Nonempty ((weakEquivalences A).Q.obj Y ≅ (weakEquivalences A).Q.obj X) := by
  classical
  let Q := (weakEquivalences A).Q
  obtain ⟨κ, hκ, hCκ⟩ := exists_regular_bound C
  -- The enriched functorial factorizations of Example A.3.4.4.
  let fan (n : ℕ) : FanFactorization S (⊤ : ObjectProperty A) n := (hA.fan n).some
  let cofan (n : ℕ) : CofanFactorization S (⊤ : ObjectProperty A) n := (hA.cofan n).some
  let fanC (α : ι) (n : ℕ) :
      FanFactorization S (⊤ : ObjectProperty (EnrichedFunctorCategory S (C α) A)) n :=
    ((hC α).fan n).some
  let cofanC (α : ι) (n : ℕ) :
      CofanFactorization S (⊤ : ObjectProperty (EnrichedFunctorCategory S (C α) A)) n :=
    ((hC α).cofan n).some
  -- The diagrams `C α → A` with values in `W`.
  let dg (α : ι) (W : Set A) : ObjectProperty (EnrichedFunctorCategory S (C α) A) :=
    fun F ↦ ∀ x, F.toEnrichedFunctor.obj x ∈ W
  -- The objects of the successor stage (iii)(b), (c) of the printed proof.
  let G : Set A → Set A := fun W ↦
    ((⋃ n : ℕ, Set.range fun D : Families (· ∈ W) (FanShape n) ↦
        (fan n).middle.obj (includeFamily le_top D)) ∪
      ⋃ n : ℕ, Set.range fun D : Families (· ∈ W) (CofanShape n) ↦
        (cofan n).middle.obj (includeFamily le_top D)) ∪
    ((⋃ (α : ι) (n : ℕ), Set.range fun p : Families (dg α W) (FanShape n) × C α ↦
        ((fanC α n).middle.obj (includeFamily le_top p.1)).toEnrichedFunctor.obj p.2) ∪
      ⋃ (α : ι) (n : ℕ), Set.range fun p : Families (dg α W) (CofanShape n) × C α ↦
        ((cofanC α n).middle.obj (includeFamily le_top p.1)).toEnrichedFunctor.obj p.2)
  have hG : Monotone G := by
    intro W W' h Y hY
    have hW : (· ∈ W) ≤ (· ∈ W') := fun _ hx ↦ h hx
    have hd (α : ι) : dg α W ≤ dg α W' := fun _ hF x ↦ h (hF x)
    simp only [G, Set.mem_union, Set.mem_iUnion, Set.mem_range] at hY ⊢
    rcases hY with ((⟨n, D, rfl⟩ | ⟨n, D, rfl⟩) | (⟨α, n, p, rfl⟩ | ⟨α, n, p, rfl⟩))
    · exact Or.inl (Or.inl ⟨n, includeFamily hW D, rfl⟩)
    · exact Or.inl (Or.inr ⟨n, includeFamily hW D, rfl⟩)
    · exact Or.inr (Or.inl ⟨α, n, (includeFamily (hd α) p.1, p.2), rfl⟩)
    · exact Or.inr (Or.inr ⟨α, n, (includeFamily (hd α) p.1, p.2), rfl⟩)
  have hsmall (W : Set A) (hW : Small.{w} W) : Small.{w} (G W) := by
    have : Small.{w} (Subtype (· ∈ W)) := hW
    have hd (α : ι) : Small.{w} (Subtype (dg α W)) :=
      small_enrichedFunctors (V := S) (C α) (B := A) (· ∈ W)
    have (n : ℕ) := small_families.{w} (· ∈ W) (FanShape n)
    have (n : ℕ) := small_families.{w} (· ∈ W) (CofanShape n)
    have (α : ι) (n : ℕ) := small_families.{w} (dg α W) (FanShape n)
    have (α : ι) (n : ℕ) := small_families.{w} (dg α W) (CofanShape n)
    infer_instance
  have hfin (J : Type) [Finite J] : #(ULift.{w} J) < κ :=
    (Cardinal.mk_lt_aleph0 (α := ULift.{w} J)).trans_le hκ.aleph0_le
  have hbound (W : Set A) (Y : A) (hY : Y ∈ G W) : ∃ (K : Type w) (s : K → A),
      #K < κ ∧ Set.range s ⊆ W ∧ Y ∈ G (Set.range s) := by
    simp only [G, Set.mem_union, Set.mem_iUnion, Set.mem_range] at hY
    rcases hY with ((⟨n, D, rfl⟩ | ⟨n, D, rfl⟩) | (⟨α, n, ⟨D, x⟩, rfl⟩ | ⟨α, n, ⟨D, x⟩, rfl⟩))
    · refine ⟨ULift.{w} (FanShape n), fun k ↦ D.obj.obj k.down, hfin _, ?_, ?_⟩
      · rintro _ ⟨k, rfl⟩
        exact D.property k.down
      · simp only [G, Set.mem_union, Set.mem_iUnion, Set.mem_range]
        exact Or.inl (Or.inl ⟨n, ⟨D.obj, fun j ↦ ⟨⟨j⟩, rfl⟩⟩, rfl⟩)
    · refine ⟨ULift.{w} (CofanShape n), fun k ↦ D.obj.obj k.down, hfin _, ?_, ?_⟩
      · rintro _ ⟨k, rfl⟩
        exact D.property k.down
      · simp only [G, Set.mem_union, Set.mem_iUnion, Set.mem_range]
        exact Or.inl (Or.inr ⟨n, ⟨D.obj, fun j ↦ ⟨⟨j⟩, rfl⟩⟩, rfl⟩)
    · refine ⟨ULift.{w} (FanShape n) × C α,
        fun k ↦ (D.obj.obj k.1.down).toEnrichedFunctor.obj k.2,
        by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
           exact Cardinal.mul_lt_of_lt hκ.aleph0_le (hfin _) (hCκ α), ?_, ?_⟩
      · rintro _ ⟨k, rfl⟩
        exact D.property k.1.down k.2
      · simp only [G, Set.mem_union, Set.mem_iUnion, Set.mem_range]
        exact Or.inr (Or.inl ⟨α, n, (⟨D.obj, fun j y ↦ ⟨(⟨j⟩, y), rfl⟩⟩, x), rfl⟩)
    · refine ⟨ULift.{w} (CofanShape n) × C α,
        fun k ↦ (D.obj.obj k.1.down).toEnrichedFunctor.obj k.2,
        by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
           exact Cardinal.mul_lt_of_lt hκ.aleph0_le (hfin _) (hCκ α), ?_, ?_⟩
      · rintro _ ⟨k, rfl⟩
        exact D.property k.1.down k.2
      · simp only [G, Set.mem_union, Set.mem_iUnion, Set.mem_range]
        exact Or.inr (Or.inr ⟨α, n, (⟨D.obj, fun j y ↦ ⟨(⟨j⟩, y), rfl⟩⟩, x), rfl⟩)
  -- The objects weakly equivalent to an object of `U`.
  let P : Set A := {Y | ∃ X, U X ∧ Nonempty (Q.obj Y ≅ Q.obj X)}
  have hfrom {Y Z : A} (f : Y ⟶ Z) (hf : weakEquivalences A f) (hY : Y ∈ P) : Z ∈ P := by
    obtain ⟨X, hX, ⟨e⟩⟩ := hY
    exact ⟨X, hX, ⟨(Localization.isoOfHom Q (weakEquivalences A) f hf).symm ≪≫ e⟩⟩
  have hto {Y Z : A} (f : Z ⟶ Y) (hf : weakEquivalences A f) (hY : Y ∈ P) : Z ∈ P := by
    obtain ⟨X, hX, ⟨e⟩⟩ := hY
    exact ⟨X, hX, ⟨Localization.isoOfHom Q (weakEquivalences A) f hf ≪≫ e⟩⟩
  have hGP (W : Set A) (hWP : W ⊆ P) : G W ⊆ P := by
    intro Y hY
    simp only [G, Set.mem_union, Set.mem_iUnion, Set.mem_range] at hY
    rcases hY with ((⟨n, D, rfl⟩ | ⟨n, D, rfl⟩) | (⟨α, n, ⟨D, x⟩, rfl⟩ | ⟨α, n, ⟨D, x⟩, rfl⟩))
    · exact hfrom ((fan n).left.component S (includeFamily le_top D))
        ((weakEquivalence_iff _).1 ((mem_trivialCofibrations_iff _).1
          ((fan n).trivialCofibration _)).2) (hWP (D.property _))
    · exact hto ((cofan n).right.component S (includeFamily le_top D))
        ((weakEquivalence_iff _).1 ((mem_trivialFibrations_iff _).1
          ((cofan n).trivialFibration _)).2) (hWP (D.property _))
    · have h := hw α _ ((weakEquivalence_iff _).1 ((mem_trivialCofibrations_iff _).1
        ((fanC α n).trivialCofibration (includeFamily le_top D))).2)
      exact hfrom _ (h x) (hWP (D.property _ x))
    · have h := hw α _ ((weakEquivalence_iff _).1 ((mem_trivialFibrations_iff _).1
        ((cofanC α n).trivialFibration (includeFamily le_top D))).2)
      exact hto _ (h x) (hWP (D.property _ x))
  have : Small.{w} ({Y | U Y} : Set A) := ‹Small.{w} (Subtype U)›
  obtain ⟨V, hUV, hVs, hGV, hVP⟩ := exists_small_closure G hG hκ hsmall hbound {Y | U Y} P
    (fun Y hY ↦ ⟨Y, hY, ⟨Iso.refl _⟩⟩) hGP
  have hmem (Y : A) (hY : Y ∈ G V) : Y ∈ V := hGV hY
  refine ⟨(· ∈ V), fun Y hY ↦ hUV hY, hVs, ⟨fun n ↦ ⟨(fan n).restrictOfMem S le_top
      fun D ↦ hmem _ (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨n, D, rfl⟩)))⟩,
    fun n ↦ ⟨(cofan n).restrictOfMem S le_top
      fun D ↦ hmem _ (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨n, D, rfl⟩)))⟩⟩,
    fun α ↦ ⟨fun n ↦ ⟨(fanC α n).restrictOfMem S le_top fun D x ↦ hmem _
      (Or.inr (Or.inl (Set.mem_iUnion₂.2 ⟨α, n, (D, x), rfl⟩)))⟩,
    fun n ↦ ⟨(cofanC α n).restrictOfMem S le_top fun D x ↦ hmem _
      (Or.inr (Or.inr (Set.mem_iUnion₂.2 ⟨α, n, (D, x), rfl⟩)))⟩⟩,
    fun Y hY ↦ hVP hY⟩

/-- **HTT Lemma A.3.4.15** for the unit category `[0]_S`, from an enriched functorial
factorization on `A` (Example A.3.4.4 for `A`): every small full subcategory `U ⊆ A` is
contained in a small chunk `V` all of whose objects are weakly equivalent to objects of `U`. -/
theorem exists_smallChunk (hA : IsChunk S (⊤ : ObjectProperty A)) (U : ObjectProperty A)
    [ObjectProperty.Small.{w} U] :
    ∃ V : ObjectProperty A, U ≤ V ∧ ObjectProperty.Small.{w} V ∧ IsChunk S V ∧
      ∀ Y, V Y → ∃ X, U X ∧
        Nonempty ((weakEquivalences A).Q.obj Y ≅ (weakEquivalences A).Q.obj X) := by
  let C : PEmpty.{1} → Type w := fun α ↦ α.elim
  let _ : ∀ α, EnrichedCategory S (C α) := fun α ↦ α.elim
  let _ : ∀ α, EnrichedOrdinaryCategory S (EnrichedFunctorCategory S (C α) A) := fun α ↦ α.elim
  let _ : ∀ α, ModelCategory (EnrichedFunctorCategory S (C α) A) := fun α ↦ α.elim
  obtain ⟨V, hUV, hVs, hV, -, hVU⟩ := exists_simultaneousChunk hA C (fun α ↦ α.elim)
    (fun α ↦ α.elim) U
  exact ⟨V, hUV, hVs, hV, hVU⟩

end Simultaneous

end

end HigherToposTheory.EnrichedChunk
