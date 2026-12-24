module

public import HigherToposTheory.Chapter7.CoveringNervePresheaf
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel

import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# The covering-nerve test for a sheaf

[HTT Corollary 7.1.3.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=715).
The projective derived restriction along a covering sieve is represented
by restriction along any linearly ordered family that generates it.
-/

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory
  MonoidalClosed CartesianMonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe v u

namespace HigherToposTheory

noncomputable section

private abbrev Psh (B : Type u) [Preorder B] := Bᵒᵖ ⥤ SSet.{u}

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

section Diagram

variable {C : Type u} [Category.{v} C]

/-- The actual simplicial mapping complex of simplicial diagrams, using the same
objectwise tensor as covering-nerve evaluation. The sheaf condition uses it for
presheaves, with `C = Bᵒᵖ`. -/
@[expose] def simplicialPresheafMappingSpace (P F : C ⥤ SSet.{u}) : SSet.{u} where
  obj n := presheafTensor P (stdSimplex.obj n.unop) ⟶ F
  map f := TypeCat.ofHom (fun α ↦
    presheafTensorMapRight P (stdSimplex.map f.unop) ≫ α)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro α
    apply NatTrans.ext
    funext V
    simp [presheafTensorMapRight]
    exact Category.id_comp _
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro α
    apply NatTrans.ext
    funext V
    simp [presheafTensorMapRight, whiskerLeft_comp, Category.assoc]

/-- A natural transformation acts on the presheaf coordinate of the objectwise tensor. -/
@[expose] def presheafTensorMapLeft {P Q : C ⥤ SSet.{u}} (f : P ⟶ Q) (K : SSet.{u}) :
    presheafTensor P K ⟶ presheafTensor Q K where
  app V := f.app V ▷ K
  naturality V W w := by
    change P.map w ▷ K ≫ f.app W ▷ K = f.app V ▷ K ≫ Q.map w ▷ K
    rw [← comp_whiskerRight, ← comp_whiskerRight, f.naturality]

/-- Precomposition by the actual map of presheaves. -/
@[expose] def simplicialPresheafMappingPrecomp (F : C ⥤ SSet.{u}) {P Q : C ⥤ SSet.{u}}
    (f : P ⟶ Q) : simplicialPresheafMappingSpace Q F ⟶ simplicialPresheafMappingSpace P F where
  app n := TypeCat.ofHom (fun α ↦ presheafTensorMapLeft f (stdSimplex.obj n.unop) ≫ α)
  naturality m n g := by
    apply ConcreteCategory.hom_ext
    intro α
    apply NatTrans.ext
    funext V
    change f.app V ▷ stdSimplex.obj n.unop ≫ (Q.obj V ◁ stdSimplex.map g.unop) ≫ α.app V =
      P.obj V ◁ stdSimplex.map g.unop ≫ f.app V ▷ stdSimplex.obj m.unop ≫ α.app V
    exact (whisker_exchange_assoc _ _ _).symm

/-- Precomposition is contravariantly functorial. -/
theorem simplicialPresheafMappingPrecomp_comp (F : C ⥤ SSet.{u}) {P Q R : C ⥤ SSet.{u}}
    (f : P ⟶ Q) (g : Q ⟶ R) :
    simplicialPresheafMappingPrecomp F (f ≫ g) =
      simplicialPresheafMappingPrecomp F g ≫ simplicialPresheafMappingPrecomp F f := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro α
  apply NatTrans.ext
  funext V
  change (f.app V ≫ g.app V) ▷ _ ≫ α.app V = f.app V ▷ _ ≫ g.app V ▷ _ ≫ α.app V
  rw [comp_whiskerRight, Category.assoc]

/-- Precomposition with the identity is the identity. -/
theorem simplicialPresheafMappingPrecomp_id (F P : C ⥤ SSet.{u}) :
    simplicialPresheafMappingPrecomp F (𝟙 P) = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro α
  apply NatTrans.ext
  funext V
  change (𝟙 (P.obj V)) ▷ _ ≫ _ = _
  rw [id_whiskerRight, Category.id_comp]
  rfl

private abbrev simplexId (n : SimplexCategoryᵒᵖ) :
    (stdSimplex.{u}.obj n.unop).obj n :=
  SSet.yonedaEquiv (𝟙 (stdSimplex.{u}.obj n.unop))

private theorem simplexId_map {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    (stdSimplex.{u}.map f.unop).app n (simplexId n) =
      (stdSimplex.{u}.obj m.unop).map f (simplexId m) := by
  rw [simplexId, ← SSet.yonedaEquiv_comp, Category.id_comp]
  have hf := (SSet.yonedaEquiv_naturality f.unop (𝟙 (stdSimplex.{u}.obj m.unop))).symm
  simpa only [Category.comp_id, Quiver.Hom.op_unop] using hf

private def mappingProbeToTensor {P F : C ⥤ SSet.{u}} {K : SSet.{u}}
    (a : K ⟶ simplicialPresheafMappingSpace P F) : presheafTensor P K ⟶ F where
  app V :=
    { app n := TypeCat.ofHom (fun x ↦ ((a.app n x.2).app V).app n (x.1, simplexId n))
      naturality m n f := by
        apply ConcreteCategory.hom_ext
        intro x
        have ha := a.naturality_apply f x.2
        let z : ((presheafTensor P (stdSimplex.obj m.unop)).obj V).obj m := (x.1, simplexId m)
        have hn := ConcreteCategory.congr_hom (((a.app m x.2).app V).naturality f) z
        change ((a.app n (K.map f x.2)).app V).app n ((P.obj V).map f x.1, simplexId n) = _
        rw [ha]
        change ((a.app m x.2).app V).app n
          ((P.obj V).map f x.1, (stdSimplex.map f.unop).app n (simplexId n)) = _
        rw [simplexId_map]
        exact hn }
  naturality V W f := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    let z : ((presheafTensor P (stdSimplex.obj n.unop)).obj V).obj n := (x.1, simplexId n)
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app ((a.app n x.2).naturality f) n) z

private def mappingProbeFromTensor {P F : C ⥤ SSet.{u}} {K : SSet.{u}}
    (a : presheafTensor P K ⟶ F) : K ⟶ simplicialPresheafMappingSpace P F where
  app n := TypeCat.ofHom (fun x ↦ presheafTensorMapRight P (SSet.yonedaEquiv.symm x) ≫ a)
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply NatTrans.ext
    funext V
    change P.obj V ◁ SSet.yonedaEquiv.symm (K.map f x) ≫ _ =
      P.obj V ◁ stdSimplex.map f.unop ≫ P.obj V ◁ SSet.yonedaEquiv.symm x ≫ _
    have hy : stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm x =
        SSet.yonedaEquiv.symm (K.map f x) := by
      simpa only [Quiver.Hom.op_unop] using SSet.yonedaEquiv_symm_naturality_left f.unop x
    rw [← hy, whiskerLeft_comp, Category.assoc]

/-- Maps from a simplicial set into the mapping complex are maps out of the objectwise tensor.
On `n`-simplices this evaluates the family at the identity simplex of `Δ[n]`. -/
def simplicialPresheafMappingHomEquiv (P F : C ⥤ SSet.{u}) (K : SSet.{u}) :
    (K ⟶ simplicialPresheafMappingSpace P F) ≃ (presheafTensor P K ⟶ F) where
  toFun := mappingProbeToTensor
  invFun := mappingProbeFromTensor
  left_inv a := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply NatTrans.ext
    funext V
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro z
    let f : m.unop ⟶ n.unop := stdSimplex.objEquiv z.2
    have hId : (stdSimplex.map f).app m (simplexId m) = z.2 := by
      rw [simplexId, ← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_map]
      exact Equiv.symm_apply_apply _ _
    have hx : (SSet.yonedaEquiv.symm x).app m z.2 = K.map f.op x :=
      SSet.yonedaEquiv_symm_app x z.2
    change ((a.app m ((SSet.yonedaEquiv.symm x).app m z.2)).app V).app m
      (z.1, simplexId m) = _
    rw [hx, a.naturality_apply f.op x]
    change ((a.app n x).app V).app m (z.1, (stdSimplex.map f).app m (simplexId m)) = _
    rw [hId]
    rfl
  right_inv a := by
    apply NatTrans.ext
    funext V
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro z
    change (a.app V).app n (z.1, (SSet.yonedaEquiv.symm z.2).app n (simplexId n)) = _
    rw [SSet.yonedaEquiv_symm_app_id]
    rfl

/-- The transposition of families is natural in the parameter. -/
theorem simplicialPresheafMappingHomEquiv_parameter {P F : C ⥤ SSet.{u}} {K L : SSet.{u}}
    (i : K ⟶ L) (a : L ⟶ simplicialPresheafMappingSpace P F) :
    simplicialPresheafMappingHomEquiv P F K (i ≫ a) =
      presheafTensorMapRight P i ≫ simplicialPresheafMappingHomEquiv P F L a := by
  rfl

/-- The transposition of families is natural in the first diagram. -/
theorem simplicialPresheafMappingHomEquiv_precomp {P Q F : C ⥤ SSet.{u}} {K : SSet.{u}}
    (f : P ⟶ Q) (a : K ⟶ simplicialPresheafMappingSpace Q F) :
    simplicialPresheafMappingHomEquiv P F K (a ≫ simplicialPresheafMappingPrecomp F f) =
      presheafTensorMapLeft f K ≫ simplicialPresheafMappingHomEquiv Q F K a := by
  rfl

end Diagram

section Preorder

variable {B : Type u} [Preorder B]

private def cotensorPrecomp {K L : SSet.{u}} (i : K ⟶ L) (F : Psh B) :
    F ⋙ ihom L ⟶ F ⋙ ihom K :=
  Functor.whiskerLeft F (MonoidalClosed.pre i)

private def tensorCotensorEquiv (P F : Psh B) (K : SSet.{u}) :
    (presheafTensor P K ⟶ F) ≃ (P ⟶ F ⋙ ihom K) where
  toFun a :=
    { app V := curry ((β_ K (P.obj V)).hom ≫ a.app V)
      naturality V W f := by
        change P.map f ≫ curry _ = curry _ ≫ (ihom K).map (F.map f)
        have hnat : P.map f ▷ K ≫ a.app W = a.app V ≫ F.map f := a.naturality f
        rw [← curry_natural_left, ← curry_natural_right, BraidedCategory.braiding_naturality_right_assoc,
          hnat, Category.assoc] }
  invFun a :=
    { app V := (β_ (P.obj V) K).hom ≫ uncurry (a.app V)
      naturality V W f := by
        change P.map f ▷ K ≫ (β_ (P.obj W) K).hom ≫ uncurry _ =
          ((β_ (P.obj V) K).hom ≫ uncurry (a.app V)) ≫ F.map f
        rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left,
          a.naturality]
        change (β_ (P.obj V) K).hom ≫ uncurry (a.app V ≫ (ihom K).map (F.map f)) = _
        rw [uncurry_natural_right, Category.assoc] }
  left_inv a := by
    apply NatTrans.ext
    funext V
    change (β_ (P.obj V) K).hom ≫ uncurry (curry ((β_ K (P.obj V)).hom ≫ a.app V)) = _
    rw [uncurry_curry, SymmetricCategory.symmetry_assoc]
  right_inv a := by
    apply NatTrans.ext
    funext V
    change curry ((β_ K (P.obj V)).hom ≫ (β_ (P.obj V) K).hom ≫ uncurry (a.app V)) = _
    rw [SymmetricCategory.symmetry_assoc, curry_uncurry]

private def mappingCotensorEquiv (P F : Psh B) (K : SSet.{u}) :
    (K ⟶ simplicialPresheafMappingSpace P F) ≃ (P ⟶ F ⋙ ihom K) :=
  (simplicialPresheafMappingHomEquiv P F K).trans (tensorCotensorEquiv P F K)

private theorem mappingCotensorEquiv_parameter {P F : Psh B} {K L : SSet.{u}} (i : K ⟶ L)
    (a : L ⟶ simplicialPresheafMappingSpace P F) :
    mappingCotensorEquiv P F K (i ≫ a) =
      mappingCotensorEquiv P F L a ≫ cotensorPrecomp i F := by
  change tensorCotensorEquiv P F K (simplicialPresheafMappingHomEquiv P F K (i ≫ a)) = _
  rw [simplicialPresheafMappingHomEquiv_parameter]
  apply NatTrans.ext
  funext V
  change curry ((β_ K (P.obj V)).hom ≫ P.obj V ◁ i ≫ _) =
    curry ((β_ L (P.obj V)).hom ≫ _) ≫ (MonoidalClosed.pre i).app (F.obj V)
  rw [curry_pre_app, BraidedCategory.braiding_naturality_left_assoc]

private theorem mappingCotensorEquiv_precomp {P Q F : Psh B} {K : SSet.{u}} (f : P ⟶ Q)
    (a : K ⟶ simplicialPresheafMappingSpace Q F) :
    mappingCotensorEquiv P F K (a ≫ simplicialPresheafMappingPrecomp F f) =
      f ≫ mappingCotensorEquiv Q F K a := by
  change tensorCotensorEquiv P F K (simplicialPresheafMappingHomEquiv P F K (a ≫ _)) = _
  rw [simplicialPresheafMappingHomEquiv_precomp]
  apply NatTrans.ext
  funext V
  change curry ((β_ K (P.obj V)).hom ≫ f.app V ▷ K ≫ _) =
    f.app V ≫ curry ((β_ K (Q.obj V)).hom ≫ _)
  rw [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc]

private theorem rlp_monomorphisms_mappingPrecomp {F P Q : Psh B} (hF : ∀ V, (F.obj V).KanComplex)
    (f : P ⟶ Q) (hf : trivialCofibrations (Psh B) f) :
    (monomorphisms SSet.{u}).rlp (simplicialPresheafMappingPrecomp F f) := by
  intro K L i hi
  let : Mono i := hi
  have hfib : fibrations (Psh B) (cotensorPrecomp i F) := by
    rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
    intro V
    change modelCategoryQuillen.J.rlp ((MonoidalClosed.pre i).app (F.obj V))
    let := hF V
    exact (modelCategoryQuillen.fibration_iff _).1 inferInstance
  rw [← fibrations_llp] at hf
  let := hf _ hfib
  constructor
  intro a b sq
  let eP := mappingCotensorEquiv P F L
  let eQ := mappingCotensorEquiv Q F K
  have sq' : CommSq (eP b) f (cotensorPrecomp i F) (eQ a) := ⟨by
    change mappingCotensorEquiv P F L b ≫ cotensorPrecomp i F =
      f ≫ mappingCotensorEquiv Q F K a
    rw [← mappingCotensorEquiv_parameter, ← mappingCotensorEquiv_precomp, sq.w]⟩
  let l := (mappingCotensorEquiv Q F L).symm sq'.lift
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply eQ.injective
    rw [mappingCotensorEquiv_parameter, Equiv.apply_symm_apply]
    exact sq'.fac_right
  · apply eP.injective
    rw [mappingCotensorEquiv_precomp, Equiv.apply_symm_apply]
    exact sq'.fac_left

private theorem weakEquivalence_mappingPrecomp_of_trivialCofibration {F P Q : Psh B}
    (hF : ∀ V, (F.obj V).KanComplex) (f : P ⟶ Q) [Cofibration f] [WeakEquivalence f] :
    simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp F f) := by
  have h := rlp_monomorphisms_mappingPrecomp hF f (mem_trivialCofibrations f)
  rw [← modelCategoryQuillen.cofibrations_eq, cofibrations_rlp] at h
  exact h.2

/-- For an objectwise Kan presheaf, precomposition with a projective weak equivalence
between projectively cofibrant presheaves is a weak equivalence of mapping complexes. -/
theorem weakEquivalence_mappingPrecomp {F P Q : Bᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ V, (F.obj V).KanComplex)
    [IsCofibrant P] [IsCofibrant Q] (f : P ⟶ Q) [WeakEquivalence f] :
    simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp F f) := by
  obtain ⟨h⟩ := (inferInstance : Nonempty (CofibrantBrownFactorization f))
  have hs := weakEquivalence_mappingPrecomp_of_trivialCofibration hF h.s
  have hi := weakEquivalence_mappingPrecomp_of_trivialCofibration hF h.i
  have hp : simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp F h.p) :=
    simplicialGeometricWeakEquivalences.of_postcomp _ _ hs (by
      rw [← simplicialPresheafMappingPrecomp_comp, h.s_p, simplicialPresheafMappingPrecomp_id]
      exact simplicialGeometricWeakEquivalences.id_mem _)
  rw [← h.fac, simplicialPresheafMappingPrecomp_comp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hp hi

/-- A family generates a sieve if its downwards closure is that sieve. -/
abbrev GeneratesCoveringSieve {I : Type u} (s : I → B) (S : Set B) : Prop :=
  ∀ V, V ∈ S ↔ ∃ i, V ≤ s i

/-- The actual inclusion of the characteristic presheaf of a sieve into the
representable characteristic presheaf of the covered object. -/
@[expose] def sieveInclusion {U : B} {S : Set B} (hS : IsLowerSet S)
    (hU : ∀ V ∈ S, V ≤ U) : sieveSimplicialPresheaf S hS ⟶ representableSimplicialPresheaf U where
  app V :=
    { app n := TypeCat.ofHom (fun a ↦ ULift.up (PLift.up (hU V.unop a.down.down)))
      naturality _ _ _ := by ext x; rfl }
  naturality _ _ _ := by ext n x; rfl

/-- The nerve of a family maps to the characteristic presheaf of the sieve
it generates. -/
@[expose] def coveringNerveAugmentation {I : Type u} [LinearOrder I] {s : I → B}
    {S : Set B} (hS : IsLowerSet S) (hs : GeneratesCoveringSieve s S) :
    coveringNervePresheaf s ⟶ sieveSimplicialPresheaf S hS where
  app V :=
    { app n := TypeCat.ofHom (fun x ↦ ULift.up (PLift.up ((hs V.unop).2
        ⟨(orderedSimplexEquiv n.unop x 0).1, (orderedSimplexEquiv n.unop x 0).2⟩)))
      naturality _ _ _ := by ext x; rfl }
  naturality _ _ _ := by ext n x; rfl

/-- The augmentation of an arbitrary generating family is a projective weak equivalence. -/
theorem weakEquivalence_coveringNerveAugmentation {I : Type u} [LinearOrder I] {s : I → B}
    {S : Set B} (hS : IsLowerSet S) (hs : GeneratesCoveringSieve s S) :
    WeakEquivalence (coveringNerveAugmentation hS hs) := by
  rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
  intro V
  by_cases hV : V.unop ∈ S
  · obtain ⟨i, hi⟩ := (hs V.unop).1 hV
    let : Nonempty { i : I // V.unop ≤ s i } := ⟨⟨i, hi⟩⟩
    have hN : IsWeaklyContractible ((coveringNervePresheaf s).obj V) :=
      isWeaklyContractible_orderedSimplex
    let e : (sieveSimplicialPresheaf S hS).obj V ≅ (Δ[0] : SSet.{u}) :=
      { hom := SSet.stdSimplex.isTerminalObj₀.from _
        inv := { app _ := TypeCat.ofHom (fun _ ↦ ULift.up (PLift.up hV))
                 naturality _ _ _ := by ext x; rfl }
        hom_inv_id := by ext n x; rfl
        inv_hom_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
    have h := SSet.stdSimplex.isTerminalObj₀.hom_ext
      ((coveringNerveAugmentation hS hs).app V ≫ e.hom)
      (SSet.stdSimplex.isTerminalObj₀.from _)
    let : IsIso e.hom := e.isIso_hom
    exact (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ e.hom).1
      (h.symm ▸ hN)
  · let g : (sieveSimplicialPresheaf S hS).obj V ⟶ (coveringNervePresheaf s).obj V :=
      { app _ := TypeCat.ofHom (fun x ↦ (hV x.down.down).elim)
        naturality _ _ _ := by ext x; exact (hV x.down.down).elim }
    let : IsIso ((coveringNerveAugmentation hS hs).app V) := by
      refine ⟨⟨g, ?_, ?_⟩⟩
      · ext n x
        exact (hV ((hs V.unop).2 ⟨_, (orderedSimplexEquiv n.unop x 0).2⟩)).elim
      · ext n x
        exact (hV x.down.down).elim
    exact simplicialGeometricWeakEquivalences.of_isIso _

/-- The actual map of covering nerves when each generator is sent to a
generator over a larger open. -/
@[expose] def coveringNerveMapOfLE {I J : Type u} [LinearOrder I] [LinearOrder J]
    {s : I → B} {t : J → B} (p : I →o J) (h : ∀ i, s i ≤ t (p i)) :
    coveringNervePresheaf s ⟶ coveringNervePresheaf t where
  app V :=
    nerveMap (show {i : I // V.unop ≤ s i} ⥤ {j : J // V.unop ≤ t j} from
      (show {i : I // V.unop ≤ s i} →o {j : J // V.unop ≤ t j} from
        ⟨fun x ↦ ⟨p x.1, x.2.trans (h x.1)⟩, fun _ _ hx ↦ p.monotone hx⟩).monotone.functor)
  naturality _ _ _ := by ext n x; rfl

/-- The general map agrees with the original functorial map on families
with equal opens. -/
theorem coveringNerveMapOfLE_eq_map {I J : Type u} [LinearOrder I] [LinearOrder J]
    {s : I → B} {t : J → B} (p : I →o J) (h : ∀ i, t (p i) = s i) :
    coveringNerveMapOfLE p (fun i ↦ (h i).symm.le) = coveringNervePresheaf_map p h := by
  ext V n x
  rfl

/-- The covering family maps into the singleton covering family of the covered object. -/
def coveringNerveToSingleton {I : Type u} [LinearOrder I] {s : I → B} {U : B}
    (h : ∀ i, s i ≤ U) :
    coveringNervePresheaf s ⟶ coveringNervePresheaf (fun _ : PUnit.{u+1} ↦ U) :=
  coveringNerveMapOfLE (OrderHom.const I PUnit.unit) h

/-- The augmentation and the singleton construction give the same actual map
from the generating nerve into the covered representable. -/
theorem coveringNerveAugmentation_sieveInclusion {I : Type u} [LinearOrder I] {s : I → B}
    {U : B} {S : Set B} (hS : IsLowerSet S) (hU : ∀ V ∈ S, V ≤ U)
    (hs : GeneratesCoveringSieve s S) :
    coveringNerveAugmentation hS hs ≫ sieveInclusion hS hU =
      coveringNerveToSingleton (fun i ↦ hU (s i) ((hs (s i)).2 ⟨i, le_rfl⟩)) ≫
        (coveringNervePresheaf_punit_iso U).hom := by
  ext V n x
  rfl

/-- The printed restriction, using the singleton identification of the
value at the covered open and the actual map of covering nerves. -/
def coveringNerveRestriction {I : Type u} [LinearOrder I] (F : Bᵒᵖ ⥤ SSet.{u})
    {s : I → B} {U : B} (h : ∀ i, s i ≤ U) :
    F.obj (op U) ⟶ coveringNerveEval F s :=
  (coveringNerveEval_punit_iso F U).inv ≫
    simplicialPresheafMappingPrecomp F (coveringNerveToSingleton h)

/-- Locality at the original sieve inclusion, computed with projectively
cofibrant trivial-fibration replacements of the characteristic presheaf. -/
@[expose] def IsLocalAtCoveringSieve (F : Bᵒᵖ ⥤ SSet.{u}) {U : B} {S : Set B}
    (hS : IsLowerSet S) (hU : ∀ V ∈ S, V ≤ U) : Prop :=
  ∀ (R : Bᵒᵖ ⥤ SSet.{u}) (r : R ⟶ sieveSimplicialPresheaf S hS),
    IsCofibrant R → trivialFibrations (Bᵒᵖ ⥤ SSet.{u}) r →
    simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp F (r ≫ sieveInclusion hS hU))

/-- The projective sheaf condition for a prescribed coverage of the basis.
The condition is locality at the actual characteristic sieve inclusions. -/
@[expose] def IsSimplicialPresheafSheaf (covers : B → Set B → Prop) (F : Bᵒᵖ ⥤ SSet.{u}) : Prop :=
  ∀ (U : B) (S : Set B) (hS : IsLowerSet S) (hU : ∀ V ∈ S, V ≤ U),
    covers U S → IsLocalAtCoveringSieve F hS hU

/-- For an objectwise Kan presheaf, precomposition along `t : A ⟶ Q` may be tested after any
cofibrant replacement of `A`: a cofibrant trivial fibration `r` and a weak equivalence `a` from
a cofibrant presheaf give the same condition. -/
theorem weakEquivalence_mappingPrecomp_comp_iff {F A P Q R : Bᵒᵖ ⥤ SSet.{u}}
    (hF : ∀ V, (F.obj V).KanComplex) (t : A ⟶ Q) (r : R ⟶ A) (a : P ⟶ A)
    [IsCofibrant R] [IsCofibrant P] [WeakEquivalence a]
    (hr : trivialFibrations (Bᵒᵖ ⥤ SSet.{u}) r) :
    simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp F (r ≫ t)) ↔
      simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp F (a ≫ t)) := by
  obtain ⟨hf, hw⟩ := (mem_trivialFibrations_iff r).1 hr
  let : Fibration r := hf
  let : WeakEquivalence r := hw
  have sq : CommSq (initial.to R) (initial.to P) r a := ⟨initial.hom_ext _ _⟩
  let i := sq.lift
  let : WeakEquivalence i := weakEquivalence_of_postcomp_of_fac sq.fac_right
  have hi := weakEquivalence_mappingPrecomp hF i
  have hfac : i ≫ r = a := sq.fac_right
  rw [← hfac, Category.assoc, simplicialPresheafMappingPrecomp_comp]
  exact ⟨fun h ↦ simplicialGeometricWeakEquivalences.comp_mem _ _ h hi,
    fun h ↦ simplicialGeometricWeakEquivalences.of_postcomp _ _ hi h⟩

/-- Locality at a sieve may be tested on any projectively cofibrant presheaf weakly
equivalent to its characteristic presheaf. -/
theorem isLocalAtCoveringSieve_iff_of_cofibrant (F : Bᵒᵖ ⥤ SSet.{u})
    (hF : ∀ V, (F.obj V).KanComplex) {U : B} {S : Set B} (hS : IsLowerSet S)
    (hU : ∀ V ∈ S, V ≤ U) {P : Bᵒᵖ ⥤ SSet.{u}} (a : P ⟶ sieveSimplicialPresheaf S hS)
    [IsCofibrant P] [WeakEquivalence a] :
    IsLocalAtCoveringSieve F hS hU ↔ simplicialGeometricWeakEquivalences
      (simplicialPresheafMappingPrecomp F (a ≫ sieveInclusion hS hU)) := by
  constructor
  · intro h
    let d := factorizationData (cofibrations (Psh B)) (trivialFibrations (Psh B))
      (initial.to (sieveSimplicialPresheaf S hS))
    have hd : IsCofibrant d.Z := (isCofibrant_iff_of_isInitial d.i initialIsInitial).2
      ((cofibration_iff _).2 d.hi)
    exact (weakEquivalence_mappingPrecomp_comp_iff hF _ d.p a d.hp).1 (h d.Z d.p hd d.hp)
  · intro h R r hR hr
    let : IsCofibrant R := hR
    exact (weakEquivalence_mappingPrecomp_comp_iff hF _ r a hr).2 h

end Preorder

section SemilatticeInf

variable {B : Type u} [SemilatticeInf B]

private lemma isCofibrant_coveringNerve {I : Type u} [LinearOrder I]
    (s : I → B) : IsCofibrant (coveringNervePresheaf s) := by
  rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
  unfold trivialFibrations
  rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp,
    projectiveKanQuillenModelCategory_geometricWeakEquivalences]
  rw [show initial.to (coveringNervePresheaf s) =
      initialIsInitial.to (coveringNervePresheaf s) from initial.hom_ext _ _]
  have h := projectiveCofibrant_coveringNervePresheaf s initialIsInitial
  simpa only [projectiveCofibrations, projectiveFibrations, diagramWeakEquivalences,
    simplicialKanQuillenModel_fibrations, simplicialKanQuillenModel_weakEquivalences] using h

/-- The source of the sheaf restriction is already projectively cofibrant. -/
theorem isProjectivelyCofibrant_representableSimplicialPresheaf (U : B) :
    IsCofibrant (representableSimplicialPresheaf U) := by
  let : IsCofibrant (coveringNervePresheaf (fun _ : PUnit.{u+1} ↦ U)) :=
    isCofibrant_coveringNerve _
  exact isCofibrant_of_cofibration (coveringNervePresheaf_punit_iso U).hom

private theorem weakEquivalence_restriction_iff {I : Type u} [LinearOrder I]
    (F : Psh B) {s : I → B} {U : B} {S : Set B} (hS : IsLowerSet S) (hU : ∀ V ∈ S, V ≤ U)
    (hs : GeneratesCoveringSieve s S) :
    simplicialGeometricWeakEquivalences
      (coveringNerveRestriction F (fun i ↦ hU (s i) ((hs (s i)).2 ⟨i, le_rfl⟩))) ↔
    simplicialGeometricWeakEquivalences
      (simplicialPresheafMappingPrecomp F (coveringNerveAugmentation hS hs ≫ sieveInclusion hS hU)) := by
  let e := coveringNervePresheaf_punit_iso U
  let me : simplicialPresheafMappingSpace (representableSimplicialPresheaf U) F ≅
      simplicialPresheafMappingSpace (coveringNervePresheaf (fun _ : PUnit.{u+1} ↦ U)) F :=
    { hom := simplicialPresheafMappingPrecomp F e.hom
      inv := simplicialPresheafMappingPrecomp F e.inv
      hom_inv_id := by rw [← simplicialPresheafMappingPrecomp_comp, e.inv_hom_id,
        simplicialPresheafMappingPrecomp_id]
      inv_hom_id := by rw [← simplicialPresheafMappingPrecomp_comp, e.hom_inv_id,
        simplicialPresheafMappingPrecomp_id] }
  rw [coveringNerveAugmentation_sieveInclusion, simplicialPresheafMappingPrecomp_comp,
    coveringNerveRestriction]
  let : IsIso (simplicialPresheafMappingPrecomp F e.hom) := me.isIso_hom
  exact ((simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso
    (coveringNerveEval_punit_iso F U).inv _)).trans
      (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso
        (simplicialPresheafMappingPrecomp F (coveringNervePresheaf_punit_iso U).hom) _).symm

/-- Locality at a single sieve is equivalent to the original restriction
test for any given linearly ordered family that generates it. -/
theorem isLocalAtCoveringSieve_iff_coveringNerveRestriction {I : Type u}
    [LinearOrder I] (F : Bᵒᵖ ⥤ SSet.{u}) (hF : ∀ V, (F.obj V).KanComplex)
    {U : B} {s : I → B} {S : Set B} (hS : IsLowerSet S) (hU : ∀ V ∈ S, V ≤ U)
    (hs : GeneratesCoveringSieve s S) :
    IsLocalAtCoveringSieve F hS hU ↔ simplicialGeometricWeakEquivalences
      (coveringNerveRestriction F (fun i ↦ hU (s i) ((hs (s i)).2 ⟨i, le_rfl⟩))) := by
  let : IsCofibrant (coveringNervePresheaf s) := isCofibrant_coveringNerve s
  let : WeakEquivalence (coveringNerveAugmentation hS hs) :=
    weakEquivalence_coveringNerveAugmentation hS hs
  rw [weakEquivalence_restriction_iff F hS hU hs]
  exact isLocalAtCoveringSieve_iff_of_cofibrant F hF hS hU _

/-- Projective fibrancy is exactly Kan fibrancy at every open. -/
theorem isProjectivelyFibrant_iff_kanValues (F : Bᵒᵖ ⥤ SSet.{u}) :
    IsFibrant F ↔ ∀ V, (F.obj V).KanComplex := by
  rw [isFibrant_iff, fibration_iff, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
  refine forall_congr' (fun V ↦ ?_)
  let e := (evaluation Bᵒᵖ SSet.{u}).obj V
  have hT : IsTerminal ((⊤_ (Psh B)).obj V) := terminalIsTerminal.isTerminalObj e
  exact ((modelCategoryQuillen.fibration_iff ((terminal.from F).app V)).symm).trans
    (isFibrant_iff_of_isTerminal _ hT).symm

/-- HTT Corollary 7.1.3.12. For each covering sieve, a projectively fibrant
presheaf satisfies the covering-nerve test for some linearly ordered family
generating the sieve exactly when it is local at the covering sieve maps. -/
theorem isSimplicialPresheafSheaf_iff_coveringNerveRestriction
    (covers : B → Set B → Prop) (F : Bᵒᵖ ⥤ SSet.{u}) (h : IsFibrant F) :
    IsSimplicialPresheafSheaf covers F ↔
      ∀ (U : B) (S : Set B) (_hS : IsLowerSet S) (hU : ∀ V ∈ S, V ≤ U),
        covers U S →
        ∃ (I : Type u) (_ : LinearOrder I) (s : I → B) (hs : GeneratesCoveringSieve s S),
          simplicialGeometricWeakEquivalences
            (coveringNerveRestriction F (fun i ↦ hU (s i) ((hs (s i)).2 ⟨i, le_rfl⟩))) := by
  have hF := (isProjectivelyFibrant_iff_kanValues F).1 h
  constructor
  · intro h U S hS hU hcover
    classical
    let : LinearOrder S := linearOrderOfSTO WellOrderingRel
    have hs : GeneratesCoveringSieve (Subtype.val : S → B) S := fun V ↦
      ⟨fun hV ↦ ⟨⟨V, hV⟩, le_rfl⟩, fun ⟨i, hi⟩ ↦ hS hi i.property⟩
    exact ⟨S, inferInstance, Subtype.val, hs,
      (isLocalAtCoveringSieve_iff_coveringNerveRestriction F hF hS hU hs).1 (h U S hS hU hcover)⟩
  · intro h U S hS hU hcover
    obtain ⟨I, hI, s, hs, hw⟩ := h U S hS hU hcover
    exact (isLocalAtCoveringSieve_iff_coveringNerveRestriction F hF hS hU hs).2 hw

end SemilatticeInf

end

end HigherToposTheory
