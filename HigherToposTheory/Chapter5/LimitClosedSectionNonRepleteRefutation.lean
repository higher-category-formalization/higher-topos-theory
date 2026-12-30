module

public import HigherToposTheory.Chapter1.EnrichedFinality
public import HigherToposTheory.Chapter1.SimplicialCones
public import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
public import HigherToposTheory.Chapter2.CartesianMappingFibers
public import HigherToposTheory.Chapter2.FibrationClasses
public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence
public import HigherToposTheory.Chapter4.GeometricUniverseLift
public import HigherToposTheory.Chapter4.RightMappingComparisonConsequences
public import HigherToposTheory.Chapter5.AccKappaSubcategory
public import HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria
public import HigherToposTheory.Chapter5.LimitClosedSectionCategories
public import HigherToposTheory.Chapter5.UndercategoryCategoricalFibration
public import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
public import LeanFormalizations.Quasicategories.FinalObjects
public import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
public import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# The printed HTT Proposition 5.4.7.11 fails for non-replete subcategories (Hub #3700)

[HTT Proposition 5.4.7.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=470)
(April 9, 2017, printed pp. 452–453) concerns a subcategory `C` of `Ĉat∞` satisfying
(a) `C` admits small limits and the inclusion `C ⊆ Ĉat∞` preserves them,
(b) `Fun(Δ¹, X) ∈ C` for `X ∈ C`, and
(c) a functor `X ⟶ Fun(Δ¹, Y)` between objects of `C` is a morphism of `C` if and only if both
evaluations are. HTT subcategories (Section 1.2.11) need not be replete, and without repleteness
the conclusion `Y ∈ C` fails. This module proves that in Lean
(`not_printedLocallyCocartesianSectionsStatement`).

The corrected replete form is `locallyCocartesianSectionsStatement` in
`HigherToposTheory/Chapter5/LimitClosedSectionCategories.lean`.

## The counterexample

* `C` is the full subcategory of `Ĉat∞ = catInfinity.{u + 1}` on the quasicategories that are
  isomorphic (not merely equivalent) to `coskZero A`, the `0`-coskeletal simplicial set on a
  set `A` with `2 ^ 2 ^ k` elements for some `k`. All of them are contractible Kan complexes,
  hence final objects of `Ĉat∞` and of `C` (`isFinal_largeCatInfinity_of_iso`,
  `isFinal_doubleExponentialSubcategory`). So `C ⟶ Δ⁰` is a trivial Kan fibration, every
  diagram in `C` has a cone in `C`, and every cone whose vertices are final objects is a limit
  diagram (`isLimitDiagram_of_forall_isFinal`). This gives (a). Condition (b) holds because
  `Fun(Δ¹, coskZero A) ≅ coskZero (A × A)` and `(2 ^ 2 ^ k) ^ 2 = 2 ^ 2 ^ (k + 1)`.
  Condition (c) holds because every functor between objects of `C` is a morphism of `C`.
* `p` is the product projection `coskZero (Fin 2) × Δ² ⟶ Δ²`. It is a coCartesian fibration with
  fibers `coskZero (Fin 2) ∈ C`, and `E = ∅`.
* `Y = Map_{Δ²}(Δ², X) ≅ coskZero (Fin 3 → Fin 2)` has `8` vertices, and `8` is not of the form
  `2 ^ 2 ^ k`. So `Y ∉ C`, although `Y` is equivalent to every object of `C`.

## Main statements

* `PrintedLocallyCocartesianSectionsStatement`: the printed statement, with (a) stated as the
  existence of limit diagrams in `C` extending every diagram indexed by a small simplicial set,
  and the preservation of limit diagrams by `C ⊆ Ĉat∞`.
* `not_printedLocallyCocartesianSectionsStatement`: its refutation, for every universe.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex terminalAugmentation sectionSpace
  sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter)
open scoped Simplicial CategoryTheory.Prod

universe w u

namespace HigherToposTheory

noncomputable section

namespace LocallyCocartesianSectionsNonRepleteCounterexample




/-- The `0`-coskeletal simplicial set on a type `A`: an `n`-simplex is an `(n + 1)`-tuple of
elements of `A`. -/
def coskZero (A : Type w) : SSet.{w} where
  obj n := Fin (n.unop.len + 1) → A
  map f := TypeCat.ofHom fun x ↦ x ∘ f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

open SSet.modelCategoryQuillen in
theorem kanComplex_of_trivialKanFibrations_terminal_from {X : SSet.{w}}
    (h : trivialKanFibrations (terminal.from X)) : X.KanComplex := by
  change HomotopicalAlgebra.Fibration (terminal.from X)
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro P Q j hj
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  exact h j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj)

namespace coskZero

variable {A : Type w}

/-- Maps into `coskZero A` are functions on vertices. -/
def homEquiv (K : SSet.{w}) : (K ⟶ coskZero A) ≃ (K _⦋0⦌ → A) where
  toFun φ k := (show Fin 1 → A from φ.app (op ⦋0⦌) k) 0
  invFun g :=
    { app n := TypeCat.ofHom fun x i ↦ g (K.map (SimplexCategory.const ⦋0⦌ n.unop i).op x)
      naturality n m f := by
        apply ConcreteCategory.hom_ext
        intro x
        funext i
        change g (K.map (SimplexCategory.const ⦋0⦌ m.unop i).op (K.map f x)) =
          g (K.map (SimplexCategory.const ⦋0⦌ n.unop (f.unop.toOrderHom i)).op x)
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
          show f ≫ (SimplexCategory.const ⦋0⦌ m.unop i).op =
            (SimplexCategory.const ⦋0⦌ n.unop (f.unop.toOrderHom i)).op from
            Quiver.Hom.unop_inj (SimplexCategory.const_comp _ _ _)] }
  left_inv φ := by
    ext n x
    funext i
    change (show Fin 1 → A from φ.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ n.unop i).op x)) 0 = φ.app n x i
    rw [NatTrans.naturality_apply]
    rfl
  right_inv g := by
    funext k
    change g (K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op k) = g k
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id]
    rfl

theorem homEquiv_comp {K L : SSet.{w}} (i : K ⟶ L) (φ : L ⟶ coskZero A) :
    homEquiv K (i ≫ φ) = homEquiv L φ ∘ i.app (op ⦋0⦌) := rfl

/-- `coskZero A ⟶ Δ⁰` is a trivial Kan fibration when `A` is nonempty. -/
theorem trivialKanFibrations_terminal_from [Nonempty A] :
    trivialKanFibrations (terminal.from (coskZero A)) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  intro P Q i hi
  have : Mono i := hi
  have hinj : Function.Injective (i.app (op ⦋0⦌)) := by
    rw [← mono_iff_injective]
    exact (NatTrans.mono_iff_mono_app i).1 inferInstance _
  refine ⟨fun {f g} sq ↦ ⟨⟨{
    l := (homEquiv Q).symm (Function.extend (i.app (op ⦋0⦌)) (homEquiv P f)
      (fun _ ↦ Classical.arbitrary A))
    fac_left := ?_
    fac_right := terminal.hom_ext _ _ }⟩⟩⟩
  apply (homEquiv P).injective
  rw [homEquiv_comp, Equiv.apply_symm_apply]
  funext x
  exact hinj.extend_apply _ _ x

theorem kanComplex [Nonempty A] : (coskZero A).KanComplex :=
  kanComplex_of_trivialKanFibrations_terminal_from trivialKanFibrations_terminal_from


/-- Currying with the factors swapped. -/
def swapCurry (P Q B : Type w) : (P × Q → B) ≃ (Q → P → B) where
  toFun g q p := g (p, q)
  invFun g x := g x.2 x.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Maps into `Fun(K, coskZero A)` are functions `L₀ → K₀ → A`. -/
def ihomHomEquiv (K L : SSet.{w}) (A : Type w) :
    (L ⟶ (ihom K).obj (coskZero A)) ≃ (L ⟶ coskZero (K _⦋0⦌ → A)) where
  toFun φ := (homEquiv L).symm fun l k ↦
    homEquiv (K ⊗ L) (((ihom.adjunction K).homEquiv L (coskZero A)).symm φ) (k, l)
  invFun g := (ihom.adjunction K).homEquiv L (coskZero A)
    ((homEquiv (K ⊗ L)).symm fun x ↦ homEquiv L g x.2 x.1)
  left_inv φ := by
    apply ((ihom.adjunction K).homEquiv L (coskZero A)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply (homEquiv (K ⊗ L)).injective
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  right_inv g := by
    apply (homEquiv L).injective
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem ihomHomEquiv_comp {K L L' : SSet.{w}} {A : Type w} (f : L' ⟶ L)
    (φ : L ⟶ (ihom K).obj (coskZero A)) :
    ihomHomEquiv K L' A (f ≫ φ) = f ≫ ihomHomEquiv K L A φ := by
  apply (homEquiv L').injective
  rw [homEquiv_comp]
  simp only [ihomHomEquiv, Equiv.coe_fn_mk, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_left_symm, homEquiv_comp]
  rfl

/-- `Fun(K, coskZero A) ≅ coskZero (K₀ → A)`. -/
def ihomIso (K : SSet.{w}) (A : Type w) :
    (ihom K).obj (coskZero A) ≅ coskZero (K _⦋0⦌ → A) :=
  Yoneda.fullyFaithful.preimageIso (NatIso.ofComponents
    (fun L ↦ Equiv.toIso (ihomHomEquiv K L.unop A)) (fun f ↦ by
      ext φ
      exact ihomHomEquiv_comp f.unop φ))

end coskZero

private theorem isIso_equivalenceCore_ι_of_kanComplex (K : SSet.{w}) [K.KanComplex] :
    IsIso (equivalenceCore K).ι := by
  let s : K ⟶ (equivalenceCore K : SSet.{w}) :=
    (SSet.equivalenceCoreLiftEquiv K K).symm (𝟙 K)
  have hs : s ≫ (equivalenceCore K).ι = 𝟙 K :=
    (SSet.equivalenceCoreLiftEquiv K K).apply_symm_apply (𝟙 K)
  exact ⟨s, (cancel_mono (equivalenceCore K).ι).1 (by
    rw [Category.assoc, hs, Category.id_comp, Category.comp_id]), hs⟩

private theorem weakEquivalence_comp_iso {X Y Z : SSet.{w}} (e : X ⟶ Y) [IsIso e] (f : Y ⟶ Z)
    (hf : simplicialGeometricWeakEquivalences f) :
    simplicialGeometricWeakEquivalences (e ≫ f) := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hf ⊢
  rw [Functor.map_comp]
  infer_instance

private theorem weakEquivalence_iso_comp {X Y Z : SSet.{w}} (f : X ⟶ Y) (e : Y ⟶ Z) [IsIso e]
    (hf : simplicialGeometricWeakEquivalences f) :
    simplicialGeometricWeakEquivalences (f ≫ e) := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at hf ⊢
  rw [Functor.map_comp]
  infer_instance

/-- The universe lift of the equivalence core of a Kan complex with trivial map to the point is
weakly contractible. -/
private theorem weakEquivalence_toPoint_ulift_core {K : SSet.{u + 1}} [K.KanComplex]
    (hK : trivialKanFibrations (terminal.from K)) :
    simplicialGeometricWeakEquivalences
      (stdSimplex.isTerminalObj₀.from
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj (equivalenceCore K : SSet.{u + 1}))) := by
  have : IsIso (equivalenceCore K).ι := isIso_equivalenceCore_ι_of_kanComplex K
  have hCore : simplicialGeometricWeakEquivalences
      (stdSimplex.isTerminalObj₀.from (equivalenceCore K : SSet.{u + 1})) := by
    rw [show stdSimplex.isTerminalObj₀.from (equivalenceCore K : SSet.{u + 1}) =
        (equivalenceCore K).ι ≫ stdSimplex.isTerminalObj₀.from K from
      stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact weakEquivalence_comp_iso _ _
      ((simplicialGeometricWeakEquivalences_toPoint_iff_trivialKanFibrations K).2 hK)
  let ePt : (SSet.uliftFunctor.{u + 2, u + 1}).obj (Δ[0] : SSet.{u + 1}) ≅
      (Δ[0] : SSet.{u + 2}) :=
    (IsTerminal.ofUniqueHom
      (fun _ ↦ SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0)))
      (fun _ _ ↦ by
        ext n x
        apply ULift.ext
        exact stdSimplex.objEquiv.injective (by ext; simp))).uniqueUpToIso
      stdSimplex.isTerminalObj₀
  rw [show stdSimplex.isTerminalObj₀.from
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj (equivalenceCore K : SSet.{u + 1})) =
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (stdSimplex.isTerminalObj₀.from (equivalenceCore K : SSet.{u + 1})) ≫ ePt.hom from
    stdSimplex.isTerminalObj₀.hom_ext _ _]
  exact weakEquivalence_iso_comp _ _
    ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u + 1, u + 2} _).2 hCore)

/-- A quasicategory isomorphic to `coskZero A` with `A` nonempty is a final object of
`Ĉat∞ = catInfinity.{u + 1}`. -/
theorem isFinal_largeCatInfinity_of_iso {X : SSet.{u + 1}} [hX : X.Quasicategory]
    {A : Type (u + 1)} [Nonempty A] (e : X ≅ coskZero A) :
    IsFinal catInfinity.{u + 1} (catInfinity.vertexEquiv.symm ⟨X, hX⟩) := by
  have hS : IsHFinal (C := catInfinitySimplicial.{u + 1})
      (⟨X, hX⟩ : SmallQuasicategory.{u + 1}) := by
    refine isHFinal_of_weakEquivalence fun d ↦ ⟨stdSimplex.isTerminalObj₀.from _, ?_⟩
    let K := (ihom d.1).obj X
    let eK : K ≅ coskZero (d.1 _⦋0⦌ → A) := (ihom d.1).mapIso e ≪≫ coskZero.ihomIso d.1 A
    have hK : trivialKanFibrations (terminal.from K) := by
      rw [show terminal.from K = eK.hom ≫ terminal.from _ from terminal.hom_ext _ _]
      exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
        coskZero.trivialKanFibrations_terminal_from
    have : K.KanComplex := kanComplex_of_trivialKanFibrations_terminal_from hK
    rw [show stdSimplex.isTerminalObj₀.from (d ⟶[SSet.{u + 2}] ⟨X, hX⟩) =
        (catInfinity.homIsoULiftEquivalenceCore d ⟨X, hX⟩).hom ≫
          stdSimplex.isTerminalObj₀.from _ from stdSimplex.isTerminalObj₀.hom_ext _ _]
    exact @weakEquivalence_comp_iso _ _ _ _ (Iso.isIso_hom _) _
      (weakEquivalence_toPoint_ulift_core hK)
  have : ∀ a b : catInfinitySimplicial.{u + 1}, (a ⟶[SSet.{u + 2}] b).KanComplex :=
    catInfinity.kanComplex_hom
  exact (SimplicialMap.isHFinal_iff_isFinal _).1
    ((isHFinal_iff_isHFinal_coherentNerve catInfinitySimplicial.{u + 1} _).1 hS)



/-! ### Full subcomplexes and finality -/

/-- A final vertex of `Z` lying in a subcomplex `C` that contains every simplex whose vertices
lie in `C` is final in `C`. -/
theorem isFinal_of_subcomplex {Z : SSet.{w}} (C : Z.Subcomplex)
    (hC : ∀ (n : ℕ) (σ : Z _⦋n⦌), (∀ i : ⦋0⦌ ⟶ ⦋n⦌, Z.map i.op σ ∈ C.obj (op ⦋0⦌)) →
      σ ∈ C.obj (op ⦋n⦌))
    (x : (C : SSet.{w}) _⦋0⦌) (hx : IsFinal Z x.1) : IsFinal (C : SSet.{w}) x := by
  intro n f hf
  obtain ⟨g, hg⟩ := hx n (f ≫ C.ι) (by rw [comp_app, types_comp_apply, hf]; rfl)
  have hmem : SSet.yonedaEquiv g ∈ C.obj (op ⦋n + 1⦌) := by
    apply hC
    intro i
    have hv : (Δ[n + 1] : SSet.{w}).map i.op (SSet.yonedaEquiv (𝟙 _)) ∈
        (boundary.{w} (n + 1)).obj (op ⦋0⦌) := by
      rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
      trivial
    have h1 : Z.map i.op (SSet.yonedaEquiv g) = (f ≫ C.ι).app _ ⟨_, hv⟩ := by
      rw [← hg, SSet.yonedaEquiv_naturality]
      rfl
    rw [h1]
    exact (f.app _ ⟨_, hv⟩).2
  refine ⟨Subcomplex.lift g ?_, ?_⟩
  · rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact hmem
  · rw [← cancel_mono C.ι, Category.assoc, Subcomplex.lift_ι, hg]

/-! ### The non-replete subcategory -/

/-- The objects of the counterexample: quasicategories isomorphic to `coskZero A` for a set `A`
with `2 ^ 2 ^ k` elements. -/
def DoubleExponentialObj (X : SSet.{w}) : Prop :=
  ∃ A : Type w, Nonempty (X ≅ coskZero A) ∧ ∃ k : ℕ, Nat.card A = 2 ^ 2 ^ k

theorem nonempty_of_card_eq {A : Type w} {k : ℕ}
    (h : Nat.card A = 2 ^ 2 ^ k) : Nonempty A :=
  (Nat.card_pos_iff.1 (by rw [h]; positivity)).1

/-- The non-replete full subcategory of `Ĉat∞` on `DoubleExponentialObj`. -/
def doubleExponentialSpec : CatInfinitySubcategorySpec.{u + 1} where
  obj X := DoubleExponentialObj X.1
  hom _ := True
  hom_of_areHomotopic _ _ := trivial
  hom_id _ _ := trivial
  hom_comp _ _ _ _ _ := trivial

/-- The subcategory `C ⊆ Ĉat∞` of the counterexample. -/
abbrev doubleExponentialSubcategory : (largeCatInfinity.{u}).Subcomplex :=
  catInfinitySubcategoryOfSpec doubleExponentialSpec.{u}

theorem mem_doubleExponentialSubcategory_iff {n : ℕ} (σ : largeCatInfinity.{u} _⦋n⦌) :
    σ ∈ doubleExponentialSubcategory.{u}.obj (op ⦋n⦌) ↔
      ∀ i : ⦋0⦌ ⟶ ⦋n⦌,
        DoubleExponentialObj (catInfinity.vertexEquiv (largeCatInfinity.{u}.map i.op σ)).1 := by
  rw [mem_catInfinitySubcategoryOfSpec_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ trivial⟩⟩

theorem mem_doubleExponentialSubcategory_vertex_iff (x : largeCatInfinity.{u} _⦋0⦌) :
    x ∈ doubleExponentialSubcategory.{u}.obj (op ⦋0⦌) ↔
      DoubleExponentialObj (catInfinity.vertexEquiv x).1 := by
  rw [mem_doubleExponentialSubcategory_iff]
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · have := h (𝟙 _)
    rwa [op_id, CategoryTheory.Functor.map_id] at this
  · rw [show i = 𝟙 _ from Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
    exact h

/-- Every object of the subcategory is final in `Ĉat∞`. -/
theorem isFinal_largeCatInfinity_of_mem {x : largeCatInfinity.{u} _⦋0⦌}
    (hx : DoubleExponentialObj (catInfinity.vertexEquiv x).1) :
    IsFinal largeCatInfinity.{u} x := by
  obtain ⟨A, ⟨e⟩, k, hk⟩ := hx
  have := nonempty_of_card_eq hk
  have := (catInfinity.vertexEquiv x).2
  have h := isFinal_largeCatInfinity_of_iso e
  rwa [show (⟨(catInfinity.vertexEquiv x).1, _⟩ : SmallQuasicategory.{u + 1}) =
    catInfinity.vertexEquiv x from rfl, Equiv.symm_apply_apply] at h

/-- Every object of the subcategory is final in it. -/
theorem isFinal_doubleExponentialSubcategory
    (x : (doubleExponentialSubcategory.{u} : SSet.{u + 2}) _⦋0⦌) :
    IsFinal (doubleExponentialSubcategory.{u} : SSet.{u + 2}) x := by
  refine isFinal_of_subcomplex _ (fun n σ hσ ↦ ?_) x
    (isFinal_largeCatInfinity_of_mem ((mem_doubleExponentialSubcategory_vertex_iff _).1 x.2))
  rw [mem_doubleExponentialSubcategory_iff]
  exact fun i ↦ (mem_doubleExponentialSubcategory_vertex_iff _).1 (hσ i)

/-- The two-element object `coskZero (Fin 2)`. -/
abbrev twoPoints : SSet.{u + 1} := coskZero (ULift.{u + 1} (Fin 2))

instance : twoPoints.{u}.KanComplex := coskZero.kanComplex

theorem doubleExponentialObj_twoPoints : DoubleExponentialObj twoPoints.{u} :=
  ⟨_, ⟨Iso.refl _⟩, 0, by simp⟩

/-- The subcategory is nonempty. -/
def twoPointsVertex : (doubleExponentialSubcategory.{u} : SSet.{u + 2}) _⦋0⦌ :=
  ⟨catInfinity.vertexEquiv.symm ⟨twoPoints, inferInstance⟩,
    (mem_doubleExponentialSubcategory_vertex_iff _).2 (by
      rw [Equiv.apply_symm_apply]
      exact doubleExponentialObj_twoPoints)⟩

/-- The subcategory is a contractible Kan complex. -/
theorem trivialKanFibrations_doubleExponentialSubcategory :
    trivialKanFibrations (terminal.from (doubleExponentialSubcategory.{u} : SSet.{u + 2})) := by
  rw [trivialKanFibrations_iff]
  intro n
  refine ⟨fun {f g} sq ↦ ⟨⟨?_⟩⟩⟩
  rcases n with _ | n
  · exact { l := SSet.yonedaEquiv.symm twoPointsVertex
            fac_left := by ext
            fac_right := terminal.hom_ext _ _ }
  · have hlast := isFinal_doubleExponentialSubcategory.{u}
      (f.app _ (boundaryLastVertex n)) n f rfl
    exact { l := hlast.choose
            fac_left := hlast.choose_spec
            fac_right := terminal.hom_ext _ _ }

instance : (doubleExponentialSubcategory.{u} : SSet.{u + 2}).KanComplex :=
  kanComplex_of_trivialKanFibrations_terminal_from trivialKanFibrations_doubleExponentialSubcategory

theorem mono_simplicialJoinInr (X Y : SSet.{w}) : Mono (simplicialJoinInr X Y) := by
  have : IsIso (simplicialJoinInr (⊥_ SSet.{w}) Y) :=
    LeanFormalizations.Quasicategories.isIso_simplicialJoinInr_initial _
  have : Mono (simplicialJoinBifunctor.map (initial.to X ×ₘ 𝟙 Y)) := simplicialJoin_map_mono _ _
  have h : simplicialJoinInr X Y =
      simplicialJoinInr (⊥_ SSet.{w}) Y ≫ simplicialJoinBifunctor.map (initial.to X ×ₘ 𝟙 Y) := by
    rw [simplicialJoinInr_naturality, Category.id_comp]
  rw [h]
  exact mono_comp _ _

/-- Condition (a), first half: every diagram in the subcategory has a limit in it. -/
theorem exists_isLimitDiagram_doubleExponentialSubcategory {K : SSet.{u + 2}}
    (q : K ⟶ (doubleExponentialSubcategory.{u} : SSet.{u + 2})) :
    ∃ g : simplicialLeftCone K ⟶ (doubleExponentialSubcategory.{u} : SSet.{u + 2}),
      simplicialLeftConeDiagram.app K ≫ g = q ∧ IsLimitDiagram g := by
  have h := trivialKanFibrations_doubleExponentialSubcategory.{u}
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  have := mono_simplicialJoinInr (Δ[0] : SSet.{u + 2}) K
  have hl := h (simplicialJoinInr (Δ[0] : SSet.{u + 2}) K) (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq q (simplicialJoinInr (Δ[0] : SSet.{u + 2}) K)
      (terminal.from _) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_left,
    isLimitDiagram_of_forall_isFinal _ fun _ ↦ isFinal_doubleExponentialSubcategory _⟩

/-- Condition (a), second half: the inclusion into `Ĉat∞` preserves limits. -/
theorem isLimitDiagram_comp_doubleExponentialSubcategory_ι {K : SSet.{u + 2}}
    (g : simplicialLeftCone K ⟶ (doubleExponentialSubcategory.{u} : SSet.{u + 2})) :
    IsLimitDiagram (g ≫ doubleExponentialSubcategory.{u}.ι) :=
  isLimitDiagram_of_forall_isFinal _ fun v ↦ isFinal_largeCatInfinity_of_mem
    ((mem_doubleExponentialSubcategory_vertex_iff _).1 (g.app _ v).2)

theorem nat_card_stdSimplex_zero (n : ℕ) : Nat.card ((Δ[n] : SSet.{w}) _⦋0⦌) = n + 1 := by
  rw [Nat.card_congr stdSimplex.obj₀Equiv, Nat.card_fin]

instance (n : ℕ) : Finite ((Δ[n] : SSet.{w}) _⦋0⦌) := Finite.of_equiv _ stdSimplex.obj₀Equiv.symm

/-- Condition (b). -/
theorem doubleExponentialObj_ihom {X : SSet.{w}} (hX : DoubleExponentialObj X) :
    DoubleExponentialObj ((ihom (Δ[1] : SSet.{w})).obj X) := by
  obtain ⟨A, ⟨e⟩, k, hk⟩ := hX
  refine ⟨(Δ[1] : SSet.{w}) _⦋0⦌ → A, ⟨(ihom _).mapIso e ≪≫ coskZero.ihomIso _ A⟩, k + 1, ?_⟩
  rw [Nat.card_fun, nat_card_stdSimplex_zero, hk, ← pow_mul, pow_succ]

theorem kanComplex_of_iso_coskZero {Y : SSet.{w}} {A : Type w} [Nonempty A] (e : Y ≅ coskZero A) :
    Y.KanComplex := by
  apply kanComplex_of_trivialKanFibrations_terminal_from
  rw [show terminal.from Y = e.hom ≫ terminal.from _ from terminal.hom_ext _ _]
  exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso _)
    coskZero.trivialKanFibrations_terminal_from

/-! ### Sections of a product projection -/

/-- Lifts of `B ⊗ L ⟶ S` through the projection `X ⊗ S ⟶ S` are maps `B ⊗ L ⟶ X`. -/
def sndLiftEquiv (X S B L : SSet.{w}) (g : B ⟶ S) :
    { f : B ⊗ L ⟶ X ⊗ S //
      f ≫ CartesianMonoidalCategory.snd X S = CartesianMonoidalCategory.fst B L ≫ g } ≃
      (B ⊗ L ⟶ X) where
  toFun f := f.1 ≫ CartesianMonoidalCategory.fst X S
  invFun h := ⟨CartesianMonoidalCategory.lift h (CartesianMonoidalCategory.fst B L ≫ g),
    CartesianMonoidalCategory.lift_snd _ _⟩
  left_inv f := by
    apply Subtype.ext
    apply CartesianMonoidalCategory.hom_ext
    · exact CartesianMonoidalCategory.lift_fst _ _
    · rw [CartesianMonoidalCategory.lift_snd]
      exact f.2.symm
  right_inv h := CartesianMonoidalCategory.lift_fst _ _

/-- Families of sections of `X ⊗ S ⟶ S` over `g : B ⟶ S` are maps `L ⟶ Fun(B, X)`. -/
def sndSectionHomEquiv (X S B L : SSet.{w}) (g : B ⟶ S) :
    (L ⟶ sectionSpace (CartesianMonoidalCategory.snd X S) g) ≃ (L ⟶ (ihom B).obj X) :=
  (sectionSpaceHomEquiv (CartesianMonoidalCategory.snd X S) g L).trans
    ((sndLiftEquiv X S B L g).trans ((ihom.adjunction B).homEquiv L X))

theorem sndSectionHomEquiv_comp {X S B L L' : SSet.{w}} (g : B ⟶ S) (f : L' ⟶ L)
    (φ : L ⟶ sectionSpace (CartesianMonoidalCategory.snd X S) g) :
    sndSectionHomEquiv X S B L' g (f ≫ φ) = f ≫ sndSectionHomEquiv X S B L g φ := by
  simp only [sndSectionHomEquiv, Equiv.trans_apply]
  change (ihom.adjunction B).homEquiv L' X
      ((sectionSpaceHomEquiv _ g L' (f ≫ φ)).1 ≫ CartesianMonoidalCategory.fst X S) =
    f ≫ (ihom.adjunction B).homEquiv L X
      ((sectionSpaceHomEquiv _ g L φ).1 ≫ CartesianMonoidalCategory.fst X S)
  rw [sectionSpaceHomEquiv_comp_parameter, Category.assoc]
  exact (ihom.adjunction B).homEquiv_naturality_left f _

/-- `Map_S(B, X ⊗ S) ≅ Fun(B, X)` over `g : B ⟶ S`. -/
def sndSectionSpaceIso (X S B : SSet.{w}) (g : B ⟶ S) :
    sectionSpace (CartesianMonoidalCategory.snd X S) g ≅ (ihom B).obj X :=
  Yoneda.fullyFaithful.preimageIso (NatIso.ofComponents
    (fun L ↦ Equiv.toIso (sndSectionHomEquiv X S B L.unop g)) (fun f ↦ by
      ext φ
      exact sndSectionHomEquiv_comp g f.unop φ))

/-! ### The counterexample -/

/-- The projection `coskZero (Fin 2) ⊗ Δ² ⟶ Δ²` of the counterexample. -/
abbrev counterexampleProjection : twoPoints.{u} ⊗ (Δ[2] : SSet.{u + 1}) ⟶ Δ[2] :=
  CartesianMonoidalCategory.snd _ _

theorem small_stdSimplex (k : ℕ) (n : SimplexCategoryᵒᵖ) :
    Small.{u} ((Δ[k] : SSet.{u + 1}).obj n) :=
  small_of_injective (f := fun x ↦ stdSimplex.objEquiv x) stdSimplex.objEquiv.injective

theorem categoricalFibrations_counterexampleProjection :
    categoricalFibrations counterexampleProjection.{u} :=
  (SimplicialMap.isCategoricalFibration_iff_categoricalFibrations _).1
    (IsCocartesianFibration.isCategoricalFibration
      (ColimitPreservingSubcategoryCriteria.isCocartesianFibration_productSnd _ _))

theorem isLocallyCocartesianFibration_counterexampleProjection :
    IsLocallyCocartesianFibration counterexampleProjection.{u} :=
  ColimitPreservingSubcategoryCriteria.isLocallyCocartesianFibration_of_isCocartesianFibration
    (ColimitPreservingSubcategoryCriteria.isCocartesianFibration_productSnd _ _)

/-- The fibers `Map_{Δ²}(Δ⁰, X) ≅ coskZero (Fin 2)` lie in the subcategory. -/
theorem doubleExponentialObj_vertexSections (s : (Δ[2] : SSet.{u + 1}) _⦋0⦌) :
    DoubleExponentialObj (vertexSections counterexampleProjection.{u} s) := by
  refine ⟨(Δ[0] : SSet.{u + 1}) _⦋0⦌ → ULift.{u + 1} (Fin 2),
    ⟨sndSectionSpaceIso _ _ _ _ ≪≫ coskZero.ihomIso _ _⟩, 0, ?_⟩
  rw [Nat.card_fun, nat_card_stdSimplex_zero]
  simp

theorem two_pow_three_ne (k : ℕ) : (2 : ℕ) ^ 3 ≠ 2 ^ 2 ^ k := by
  intro h
  have h3 := Nat.pow_right_injective (le_refl 2) h
  rcases k with _ | _ | k
  · simp at h3
  · simp at h3
  · have : 4 ≤ 2 ^ (k + 2) := by
      rw [pow_add]
      have := Nat.one_le_two_pow (n := k)
      omega
    omega

/-- The full subcategory `Y ⊆ Map_{Δ²}(Δ², X)` of all sections (`E = ∅`) does not lie in the
subcategory: it is isomorphic to `coskZero (Fin 3 → Fin 2)`, with `8` vertices. -/
theorem not_doubleExponentialObj_edgeCocartesianSections :
    ¬ DoubleExponentialObj
      (edgeCocartesianSections counterexampleProjection.{u} ∅ : SSet.{u + 1}) := by
  rintro ⟨A, ⟨e⟩, k, hk⟩
  let e₀ : (edgeCocartesianSections counterexampleProjection.{u} ∅ : SSet.{u + 1}) _⦋0⦌ ≃ A :=
    (e.app (op ⦋0⦌)).toEquiv.trans (Equiv.funUnique (Fin 1) A)
  let e₁ : (edgeCocartesianSections counterexampleProjection.{u} ∅ : SSet.{u + 1}) _⦋0⦌ ≃
      ((Δ[2] : SSet.{u + 1}) _⦋0⦌ → ULift.{u + 1} (Fin 2)) :=
    (Equiv.subtypeUnivEquiv fun x ↦
      (mem_fullSubcategory_obj_zero _ _).2 fun _ he ↦ he.elim).trans
      (((sndSectionSpaceIso _ _ _ (𝟙 _) ≪≫ coskZero.ihomIso _ _).app (op ⦋0⦌)).toEquiv.trans
        (Equiv.funUnique (Fin 1) _))
  have h8 : Nat.card A = 2 ^ 3 := by
    rw [Nat.card_congr (e₀.symm.trans e₁), Nat.card_fun, nat_card_stdSimplex_zero]
    simp
  exact two_pow_three_ne k (h8.symm.trans hk)

theorem DoubleExponentialObj.kanComplex {X : SSet.{w}} (h : DoubleExponentialObj X) :
    X.KanComplex := by
  obtain ⟨A, ⟨e⟩, k, hk⟩ := h
  have := nonempty_of_card_eq hk
  exact kanComplex_of_iso_coskZero e

/-! ### The printed statement and its refutation -/

end LocallyCocartesianSectionsNonRepleteCounterexample

open LocallyCocartesianSectionsNonRepleteCounterexample

/-- **[HTT Proposition 5.4.7.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=470), as
printed.** -/
def PrintedLocallyCocartesianSectionsStatement : Prop :=
  ∀ C : CatInfinitySubcategorySpec.{u + 1},
    (∀ {K : SSet.{u + 2}}, (∀ n : SimplexCategoryᵒᵖ, Small.{u} (K.obj n)) →
      ∀ q : K ⟶ (catInfinitySubcategoryOfSpec C : SSet.{u + 2}),
        ∃ g : simplicialLeftCone K ⟶ (catInfinitySubcategoryOfSpec C : SSet.{u + 2}),
          simplicialLeftConeDiagram.app K ≫ g = q ∧ IsLimitDiagram g) →
    (∀ {K : SSet.{u + 2}}, (∀ n : SimplexCategoryᵒᵖ, Small.{u} (K.obj n)) →
      ∀ g : simplicialLeftCone K ⟶ (catInfinitySubcategoryOfSpec C : SSet.{u + 2}),
        IsLimitDiagram g → IsLimitDiagram (g ≫ (catInfinitySubcategoryOfSpec C).ι)) →
    (∀ X : SmallQuasicategory.{u + 1}, C.obj X →
      C.obj ⟨(ihom (Δ[1] : SSet.{u + 1})).obj X.1,
        @functorSimplicialSet_quasicategory _ _ X.2⟩) →
    (∀ X Y : SmallQuasicategory.{u + 1}, C.obj X → C.obj Y →
      ∀ f : X.1 ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y.1,
        C.hom (C := X) (D := ⟨_, @functorSimplicialSet_quasicategory _ _ Y.2⟩) f ↔
          ∀ v : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1],
            C.hom (C := X) (D := Y) (f ≫ arrowEvaluation v Y.1)) →
    ∀ {X S : SSet.{u + 1}} (p : X ⟶ S),
      (∀ n : SimplexCategoryᵒᵖ, Small.{u} (S.obj n)) →
      categoricalFibrations p → IsLocallyCocartesianFibration p →
      (∀ s : S _⦋0⦌, ∃ h : (vertexSections p s).Quasicategory, C.obj ⟨_, h⟩) →
      (∀ (e : (Δ[1] : SSet.{u + 1}) ⟶ S) (F : correspondenceFiber (pullback.snd p e) 0 ⟶
          correspondenceFiber (pullback.snd p e) 1),
        (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F →
          ∀ h₀ h₁, C.hom (C := ⟨_, h₀⟩) (D := ⟨_, h₁⟩) F) →
      ∀ E : Set ((Δ[1] : SSet.{u + 1}) ⟶ S),
        ∃ hY : (edgeCocartesianSections p E : SSet.{u + 1}).Quasicategory,
          C.obj ⟨_, hY⟩ ∧
            ∀ Z : SmallQuasicategory.{u + 1}, C.obj Z →
              ∀ f : Z.1 ⟶ (edgeCocartesianSections p E : SSet.{u + 1}),
                C.hom (C := Z) (D := ⟨_, hY⟩) f ↔
                  ∀ (s : S _⦋0⦌) (h : (vertexSections p s).Quasicategory),
                    C.hom (C := Z) (D := ⟨_, h⟩) (f ≫ edgeCocartesianSectionsEvaluation p E s)

/-- **The printed HTT Proposition 5.4.7.11 is false.** -/
theorem not_printedLocallyCocartesianSectionsStatement :
    ¬ PrintedLocallyCocartesianSectionsStatement.{u} := by
  intro h
  obtain ⟨_, hY, -⟩ := h doubleExponentialSpec
    (fun _ q ↦ exists_isLimitDiagram_doubleExponentialSubcategory q)
    (fun _ g _ ↦ isLimitDiagram_comp_doubleExponentialSubcategory_ι g)
    (fun _ hX ↦ doubleExponentialObj_ihom hX)
    (fun _ _ _ _ _ ↦ ⟨fun _ _ ↦ trivial, fun _ ↦ trivial⟩)
    counterexampleProjection (small_stdSimplex 2)
    categoricalFibrations_counterexampleProjection
    isLocallyCocartesianFibration_counterexampleProjection
    (fun s ↦ by
      have := (doubleExponentialObj_vertexSections s).kanComplex
      exact ⟨inferInstance, doubleExponentialObj_vertexSections s⟩)
    (fun _ _ _ _ _ ↦ trivial) ∅
  exact not_doubleExponentialObj_edgeCocartesianSections hY

end

end HigherToposTheory
