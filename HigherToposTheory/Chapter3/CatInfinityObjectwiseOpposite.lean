module

public import HigherToposTheory.Chapter3.CatInfinity
public import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHornRealization
public import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidStandardSimplex
import all LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHornRealization
import all LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidAdjunction
import LeanFormalizations.Quasicategories.KanQuillenCriterion
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import HigherToposTheory.Chapter2.JoyalBergnerComparison
import Mathlib.CategoryTheory.Monoidal.Closed.Functor
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
public import LeanFormalizations.Quasicategories.CartesianFibrationOpposite

/-!
# Objectwise opposition on the original Cat∞ classifier

For HTT Proposition 6.3.1.7 (printed p. 601), apply the ordinal-groupoid singular
functor to the native Kan Hom objects of the Book's classifier. The relative
boundary is the union of the ordinary simplex and all ordinal-groupoid cofaces.
Its anodyne inclusion gives a trivial fibration on each Hom object and hence a
trivial fibration from the singular coherent nerve to the original classifier.

Opposition of a codiscrete weight fixes its vertices. Applying it to the
parameter, and applying simplicial opposition to the family, defines a
covariant endomorphism of the singular coherent nerve. Restriction computes
the actual opposite functor on each original interval edge. A section of
the trivial fibration gives a representative on the original classifier.
The construction uses the same small quasicategories in each universe.

The ambient classifier uses the opposite of the coherent nerve. Conjugation
by the native nerve-opposite isomorphism gives the corresponding operation
on that model.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.CompleteSegalSpaces
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.CatInfinityObjectwiseOpposite

/-! ### Relative coface inclusions -/

private abbrev weight (n : ℕ) := ordinalGroupoidNerve.{u}.obj ⦋n⦌

private abbrev weightSimplex (n : ℕ) := simplexToOrdinalGroupoid.{u}.app ⦋n⦌

private abbrev firstCoface (n : ℕ) : weight.{u} n ⟶ weight.{u} (n + 1) :=
  ordinalGroupoidNerve.map (SimplexCategory.δ 0)

private abbrev vertex {n : ℕ} {d : SimplexCategoryᵒᵖ} (x : (weight.{u} n).obj d)
    (k : Fin (d.unop.len + 1)) : Fin (n + 1) :=
  (x.obj k).as.down

private theorem mem_boundary {n : ℕ} {d : SimplexCategoryᵒᵖ} (x : (weight.{u} n).obj d) :
    x ∈ (ordinalGroupoidBoundary n).obj d ↔ ∃ j, ∀ k, vertex x k ≠ j := by
  simp only [ordinalGroupoidBoundary, Subfunctor.iSup_obj, Set.mem_iUnion]
  exact exists_congr fun j ↦ forall_congr' fun k ↦ by
    change vertex x k ∈ ({j} : Finset (Fin (n + 1)))ᶜ ↔ _
    simp

/-- The image of the ordinary simplex consists of the monotone vertex tuples. -/
private theorem mem_ordinary {n : ℕ} {d : SimplexCategoryᵒᵖ} (x : (weight.{u} n).obj d) :
    x ∈ (Subcomplex.range (weightSimplex n)).obj d ↔ Monotone (vertex x) := by
  constructor
  · rintro ⟨s, rfl⟩
    exact (stdSimplex.asOrderHom s).monotone
  · intro h
    refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨vertex x, h⟩), ?_⟩
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim (α := Unit) _ _)
    change Codiscrete.mk (ULift.up ((SimplexCategory.Hom.mk ⟨vertex x, h⟩).toOrderHom k)) = x.obj k
    exact Codiscrete.ext (by rfl)

private theorem firstCoface_vertex {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : (weight.{u} n).obj d) (k : Fin (d.unop.len + 1)) :
    vertex ((firstCoface n).app d x) k = (vertex x k).succ :=
  congrFun Fin.succAbove_zero _

private instance firstCoface_mono (n : ℕ) : Mono (firstCoface.{u} n) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  apply ConcreteCategory.mono_of_injective
  intro x y h
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim (α := Unit) _ _)
  apply Codiscrete.ext
  apply ULift.ext
  apply Fin.succ_injective _
  simpa only [firstCoface_vertex] using congrArg (fun z ↦ vertex z k) h

private theorem firstCoface_range {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : (weight.{u} (n + 1)).obj d) :
    x ∈ (Subcomplex.range (firstCoface n)).obj d ↔ ∀ k, vertex x k ≠ 0 := by
  constructor
  · rintro ⟨y, rfl⟩ k
    rw [firstCoface_vertex]
    exact Fin.succ_ne_zero _
  · intro h
    choose f hf using fun k ↦ Fin.exists_succAbove_eq (h k)
    refine ⟨Codiscrete.functor (fun k ↦ ULift.up (f k)), ?_⟩
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim (α := Unit) _ _)
    change Codiscrete.mk (ULift.up ((0 : Fin (n + 2)).succAbove (f k))) = x.obj k
    exact Codiscrete.ext (ULift.ext (hf k))

/-- The actual relative boundary inside the ordinal-groupoid weight. -/
abbrev relativeBoundary (n : ℕ) : (ordinalGroupoidNerve.{u}.obj ⦋n⦌).Subcomplex :=
  ordinalGroupoidBoundary n ⊔ Subcomplex.range (simplexToOrdinalGroupoid.app ⦋n⦌)

private theorem boundary_union (n : ℕ) :
    ordinalGroupoidBoundary.{u} (n + 1) =
      ordinalGroupoidHorn (n + 1) 0 ⊔ Subcomplex.range (firstCoface n) := by
  ext d x
  rw [Subfunctor.max_obj, Set.mem_union, mem_boundary, firstCoface_range]
  change (∃ j, ∀ k, vertex x k ≠ j) ↔
    (∃ j, j ≠ 0 ∧ ∀ k, vertex x k ≠ j) ∨ (∀ k, vertex x k ≠ 0)
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : j = 0
    · exact Or.inr (h ▸ hj)
    · exact Or.inl ⟨j, h, hj⟩
  · rintro (⟨j, _, hj⟩ | h)
    · exact ⟨j, hj⟩
    · exact ⟨0, h⟩

private theorem mem_standard_face {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : (Δ[n] : SSet.{u}).obj d) (j : Fin (n + 1)) :
    x ∈ (stdSimplex.face {j}ᶜ).obj d ↔ ∀ k, stdSimplex.asOrderHom x k ≠ j := by
  change Finset.image (stdSimplex.asOrderHom x) Finset.univ ⊆ {j}ᶜ ↔ _
  simp

private theorem ordinary_preimage_horn (n : ℕ) :
    (ordinalGroupoidHorn.{u} (n + 1) 0).preimage (weightSimplex (n + 1)) =
      SSet.horn (n + 1) 0 := by
  ext d x
  change (∃ j, j ≠ 0 ∧ ∀ k, stdSimplex.asOrderHom x k ≠ j) ↔ _
  rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj, hk⟩
    exact ⟨⟨j, hj⟩, (mem_standard_face x j).2 hk⟩
  · rintro ⟨j, hj⟩
    exact ⟨j.1, j.2, (mem_standard_face x j.1).1 hj⟩

private theorem ordinary_preimage_boundary (n : ℕ) :
    (ordinalGroupoidBoundary.{u} n).preimage (weightSimplex n) = SSet.boundary n := by
  ext d x
  change (weightSimplex n).app d x ∈ (ordinalGroupoidBoundary n).obj d ↔ _
  rw [mem_boundary, SSet.boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
  exact exists_congr fun j ↦ (mem_standard_face x j).symm

private theorem firstCoface_preimage_horn (n : ℕ) :
    (ordinalGroupoidHorn.{u} (n + 1) 0).preimage (firstCoface n) =
      ordinalGroupoidBoundary n := by
  ext d x
  rw [mem_boundary]
  change (∃ j, j ≠ 0 ∧ ∀ k, vertex ((firstCoface n).app d x) k ≠ j) ↔ _
  simp only [firstCoface_vertex]
  constructor
  · rintro ⟨j, hj, hk⟩
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
    rw [Fin.succAbove_zero] at hk
    exact ⟨i, fun k h ↦ hk k (congrArg Fin.succ h)⟩
  · rintro ⟨j, hj⟩
    exact ⟨j.succ, Fin.succ_ne_zero _, fun k h ↦ hj k (Fin.succ_injective _ h)⟩

private theorem firstCoface_preimage_ordinary (n : ℕ) :
    (Subcomplex.range (weightSimplex.{u} (n + 1))).preimage (firstCoface n) =
      Subcomplex.range (weightSimplex n) := by
  ext d x
  change (firstCoface n).app d x ∈ (Subcomplex.range (weightSimplex _)).obj d ↔ _
  rw [mem_ordinary, mem_ordinary]
  simp only [Monotone, firstCoface_vertex, Fin.succ_le_succ_iff]

private theorem isPushout_preimage_union {X Y : SSet.{u}} (A : Y.Subcomplex) (i : X ⟶ Y)
    [Mono i] :
    IsPushout (A.fromPreimage i) (A.preimage i).ι
      (Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ Subcomplex.range i))
      (Subcomplex.lift i (le_sup_right : Subcomplex.range i ≤ A ⊔ Subcomplex.range i)) := by
  let B := A.preimage i
  have hr : Subcomplex.range (B.ι ≫ i) = A ⊓ Subcomplex.range i := by
    ext d y
    change (∃ x : B.obj d, i.app d x.1 = y) ↔
      y ∈ A.obj d ∧ ∃ x, i.app d x = y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨hx, x, rfl⟩
    · rintro ⟨hy, x, rfl⟩
      exact ⟨⟨x, hy⟩, rfl⟩
  let e : B.toSSet ≅ (A ⊓ Subcomplex.range i).toSSet :=
    asIso (Subcomplex.toRange (B.ι ≫ i)) ≪≫ Subcomplex.toSSetFunctor.mapIso (eqToIso hr)
  have he : e.hom ≫ (A ⊓ Subcomplex.range i).ι = B.ι ≫ i :=
    Subcomplex.toRange_ι _
  let sq : Subcomplex.BicartSq (A ⊓ Subcomplex.range i) A (Subcomplex.range i)
      (A ⊔ Subcomplex.range i) := ⟨rfl, rfl⟩
  refine sq.isPushout.of_iso' e (Iso.refl _) (asIso (Subcomplex.toRange i)) (Iso.refl _) ?_ ?_ ?_ ?_
  · apply (cancel_mono A.ι).1
    change e.hom ≫ Subcomplex.homOfLE inf_le_left ≫ A.ι = A.fromPreimage i ≫ A.ι
    rw [Subcomplex.homOfLE_ι, Subcomplex.fromPreimage_ι, he]
  · apply (cancel_mono (Subcomplex.range i).ι).1
    change e.hom ≫ Subcomplex.homOfLE inf_le_right ≫ (Subcomplex.range i).ι =
      B.ι ≫ Subcomplex.toRange i ≫ (Subcomplex.range i).ι
    rw [Subcomplex.homOfLE_ι, Subcomplex.toRange_ι, he]
  · simp
  · apply (cancel_mono (A ⊔ Subcomplex.range i).ι).1
    simp [Category.assoc]

private theorem anodyne_union {X Y : SSet.{u}} (A : Y.Subcomplex) (i : X ⟶ Y) [Mono i]
    (h : anodyneExtensions (A.preimage i).ι) :
    anodyneExtensions (Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ Subcomplex.range i)) :=
  anodyneExtensions.of_isPushout (isPushout_preimage_union A i) h

private theorem anodyne_of_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} [Mono g]
    (hf : anodyneExtensions f) (hfg : anodyneExtensions (f ≫ g)) : anodyneExtensions g := by
  let := (anodyneExtensions_iff_mono_and_isIso_toKanHomotopyCategory_map f).1 hf |>.2
  have : IsIso (toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map g) := by
    rw [← Functor.map_comp]
    exact (anodyneExtensions_iff_mono_and_isIso_toKanHomotopyCategory_map _).1 hfg |>.2
  exact (anodyneExtensions_iff_mono_and_isIso_toKanHomotopyCategory_map g).2
    ⟨inferInstance, IsIso.of_isIso_comp_left (toKanHomotopyCategory.map f) _⟩

/-- The relative coface inclusion is ordinary anodyne in every dimension.
Adjoin the ordinary simplex to the groupoid horn along the ordinary horn.
The remaining groupoid coface attaches along its own relative boundary. -/
theorem anodyneExtensions_relativeBoundary (n : ℕ) :
    anodyneExtensions (relativeBoundary.{u} n).ι := by
  induction n with
  | zero =>
    have ht : relativeBoundary.{u} 0 = ⊤ := by
      apply top_unique
      intro d x _
      apply Or.inr
      exact (mem_ordinary x).2 (fun i j _ ↦ by
        change (vertex x i : Fin 1) ≤ vertex x j
        rw [Fin.eq_zero (vertex x i), Fin.eq_zero (vertex x j)])
    rw [ht]
    exact anodyneExtensions.of_isIso _
  | succ n ih =>
    let H := ordinalGroupoidHorn.{u} (n + 1) 0
    let A := H ⊔ Subcomplex.range (weightSimplex (n + 1))
    let B := relativeBoundary.{u} (n + 1)
    have h : anodyneExtensions (Subcomplex.homOfLE (le_sup_left : H ≤ A)) := by
      let := mono_simplexToOrdinalGroupoid_app (⦋n + 1⦌)
      apply anodyne_union
      rw [ordinary_preimage_horn]
      exact anodyneExtensions.horn_ι _
    have h' : anodyneExtensions A.ι :=
      anodyne_of_comp h (anodyneExtensions_ordinalGroupoidHorn 0)
    have hA : A ⊔ Subcomplex.range (firstCoface n) = B := by
      change (_ ⊔ _) ⊔ _ = ordinalGroupoidBoundary _ ⊔ _
      rw [boundary_union]
      ac_rfl
    have hpre : A.preimage (firstCoface n) = relativeBoundary n := by
      rw [Subcomplex.preimage_max, firstCoface_preimage_horn, firstCoface_preimage_ordinary]
    have h'' : anodyneExtensions (Subcomplex.homOfLE (le_sup_left : A ≤
        A ⊔ Subcomplex.range (firstCoface n))) :=
      anodyne_union A (firstCoface n) (hpre ▸ ih)
    have hl : A ≤ B := hA ▸ le_sup_left
    have h''B : anodyneExtensions (Subcomplex.homOfLE hl) := by
      let e : (A ⊔ Subcomplex.range (firstCoface n)).toSSet ≅ B.toSSet :=
        Subcomplex.toSSetFunctor.mapIso (eqToIso hA)
      let a : Arrow.mk (Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ Subcomplex.range (firstCoface n))) ≅
          Arrow.mk (Subcomplex.homOfLE hl) := Arrow.isoMk (Iso.refl A.toSSet) e (by
        apply (cancel_mono B.ι).1
        change (𝟙 _ ≫ Subcomplex.homOfLE hl) ≫ B.ι =
          (Subcomplex.homOfLE le_sup_left ≫ e.hom) ≫ B.ι
        rw [Category.id_comp, Category.assoc, Subcomplex.homOfLE_ι]
        rfl)
      exact (anodyneExtensions.arrow_mk_iso_iff a).1 h''
    exact anodyne_of_comp h''B h'


/-! ### Restriction on mapping objects and coherent nerves -/

/-- Restriction of a singular simplex along the actual ordinary weight inclusion. -/
def restrict : ordinalGroupoidSingular.{u} ⟶ 𝟭 SSet.{u} where
  app X :=
    { app d := ↾fun f ↦ yonedaEquiv (simplexToOrdinalGroupoid.app d.unop ≫ f)
      naturality d e θ := by
        apply ConcreteCategory.hom_ext
        intro f
        change (ordinalGroupoidNerve.obj d.unop ⟶ X) at f
        change yonedaEquiv (simplexToOrdinalGroupoid.app e.unop ≫
          ordinalGroupoidNerve.map θ.unop ≫ f) =
          X.map θ.unop.op (yonedaEquiv (simplexToOrdinalGroupoid.app d.unop ≫ f))
        apply yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply, ← yonedaEquiv_symm_naturality_left,
          Equiv.symm_apply_apply, ← Category.assoc, ← simplexToOrdinalGroupoid.naturality,
          Category.assoc] }
  naturality X Y g := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro f
    change (ordinalGroupoidNerve.obj d.unop ⟶ X) at f
    change yonedaEquiv (simplexToOrdinalGroupoid.app d.unop ≫ f ≫ g) =
      g.app d (yonedaEquiv (simplexToOrdinalGroupoid.app d.unop ≫ f))
    rw [← yonedaEquiv_comp, Category.assoc]

private theorem transpose_app {A X : SSet.{u}} (f : ordinalGroupoidRealization.obj A ⟶ X)
    {d : SimplexCategoryᵒᵖ} (x : A.obj d) :
    (ordinalGroupoidAdjunction.{u}.homEquiv A X f).app d x =
      (ordinalGroupoidRealizationStdSimplexIso.{u}.app d.unop).inv ≫
      ordinalGroupoidRealization.{u}.map (SSet.yonedaEquiv.symm x) ≫ f := by
  have h := simplicialWeightsYonedaAdjunction_homEquiv_app
    ordinalGroupoidNerve.{u} (P := A) (X := X) f x
  exact congrArg ULift.down h

private theorem transpose_standard {X : SSet.{u}} (n : ℕ) (f : weight.{u} n ⟶ X) :
    yonedaEquiv (ordinalGroupoidAdjunction.homEquiv Δ[n] X
      ((ordinalGroupoidRealizationStdSimplexIso.app ⦋n⦌).hom ≫ f)) = f := by
  change (ordinalGroupoidAdjunction.homEquiv Δ[n] X
      ((ordinalGroupoidRealizationStdSimplexIso.app ⦋n⦌).hom ≫ f)).app (op ⦋n⦌)
        (yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) = f
  rw [transpose_app, Equiv.symm_apply_apply, ordinalGroupoidRealization.map_id]
  change (ordinalGroupoidRealizationStdSimplexIso.app ⦋n⦌).inv ≫
    𝟙 _ ≫ (ordinalGroupoidRealizationStdSimplexIso.app ⦋n⦌).hom ≫ f = f
  rw [Category.id_comp, Iso.inv_hom_id_assoc]

private noncomputable def ordinaryToRealization : 𝟭 SSet.{u} ⟶ ordinalGroupoidRealization :=
  ordinalGroupoidAdjunction.unit ≫ Functor.whiskerLeft ordinalGroupoidRealization restrict

private theorem transpose_restrict {A X : SSet.{u}} (f : ordinalGroupoidRealization.obj A ⟶ X) :
    ordinalGroupoidAdjunction.homEquiv A X f ≫ restrict.app X =
      ordinaryToRealization.app A ≫ f := by
  rw [Adjunction.homEquiv_unit, Category.assoc, restrict.naturality]
  rfl

private theorem ordinaryToRealization_standard (n : ℕ) :
    ordinaryToRealization.{u}.app Δ[n] ≫
      (ordinalGroupoidRealizationStdSimplexIso.app ⦋n⦌).hom = weightSimplex n := by
  rw [← transpose_restrict]
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp]
  change yonedaEquiv (weightSimplex n ≫ yonedaEquiv
    (ordinalGroupoidAdjunction.homEquiv Δ[n] _ (ordinalGroupoidRealizationStdSimplexIso.app ⦋n⦌).hom)) = _
  have h := transpose_standard n (𝟙 (weight.{u} n))
  rw [Category.comp_id] at h
  rw [h, Category.comp_id]

private theorem ordinaryToRealization_boundary (n : ℕ) :
    ordinaryToRealization.{u}.app (SSet.boundary n) ≫ (ordinalGroupoidRealizationBoundaryIso n).hom ≫
        (ordinalGroupoidBoundary n).ι =
      (SSet.boundary n).ι ≫ weightSimplex n := by
  rw [ordinalGroupoidRealizationBoundaryIso_hom_ι, ← NatTrans.naturality_assoc]
  change (SSet.boundary n).ι ≫ ordinaryToRealization.app Δ[n] ≫
    (ordinalGroupoidRealizationStdSimplexIso.app ⦋n⦌).hom = _
  rw [ordinaryToRealization_standard]

open HomotopicalAlgebra

/-- Restriction from the groupoid weights is a trivial Kan fibration on a Kan complex. -/
theorem restrict_rlp_monomorphisms (K : SSet.{u}) [K.KanComplex] :
    (monomorphisms SSet.{u}).rlp (restrict.app K) := by
  rw [SSet.rlp_monomorphisms]
  rintro A' B' _ ⟨n⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let D := SSet.boundary.{u} n
  let B := ordinalGroupoidBoundary.{u} n
  let i := weightSimplex.{u} n
  let e := ordinalGroupoidRealizationBoundaryIso.{u} n
  let E := ordinalGroupoidRealizationStdSimplexIso.{u}.app ⦋n⦌
  let P := B.preimage i
  let j := B.fromPreimage i
  let d : D.toSSet ≅ P.toSSet :=
    Subcomplex.toSSetFunctor.mapIso (eqToIso (ordinary_preimage_boundary n).symm)
  let t := (ordinalGroupoidAdjunction.homEquiv D.toSSet K).symm a
  let g : B.toSSet ⟶ K := e.inv ≫ t
  have hj : d.hom ≫ j = ordinaryToRealization.app D.toSSet ≫ e.hom := by
    apply (cancel_mono B.ι).1
    change (d.hom ≫ j) ≫ B.ι = (ordinaryToRealization.app D.toSSet ≫ e.hom) ≫ B.ι
    rw [Category.assoc, Category.assoc, Subcomplex.fromPreimage_ι]
    exact (ordinaryToRealization_boundary n).symm
  have hw : j ≫ g = P.ι ≫ b := by
    apply (cancel_epi d.hom).1
    rw [← Category.assoc, hj, Category.assoc]
    change ordinaryToRealization.app D.toSSet ≫ e.hom ≫ e.inv ≫ t =
      d.hom ≫ P.ι ≫ b
    rw [Iso.hom_inv_id_assoc, ← transpose_restrict, Equiv.apply_symm_apply]
    exact sq.w
  let := mono_simplexToOrdinalGroupoid_app (⦋n⦌)
  let p := isPushout_preimage_union B i
  let k := p.desc g b hw
  have hf : HasLiftingProperty (relativeBoundary.{u} n).ι (terminal.from K) :=
    anodyneExtensions_relativeBoundary n (terminal.from K)
      ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  let sq' : CommSq k (relativeBoundary.{u} n).ι (terminal.from K) (terminal.from _) := ⟨by simp⟩
  let := hf.sq_hasLift sq'
  let l := sq'.lift
  have hB : B.ι ≫ l = g := by
    change (Subcomplex.homOfLE le_sup_left ≫ (relativeBoundary.{u} n).ι) ≫ l = g
    rw [Category.assoc, sq'.fac_left, p.inl_desc]
  have hi : i ≫ l = b := by
    change (Subcomplex.lift i le_sup_right ≫ (relativeBoundary.{u} n).ι) ≫ l = b
    rw [Category.assoc, sq'.fac_left, p.inr_desc]
  refine CommSq.HasLift.mk'
    ⟨ordinalGroupoidAdjunction.homEquiv Δ[n] K (E.hom ≫ l), ?_, ?_⟩
  · rw [← ordinalGroupoidAdjunction.homEquiv_naturality_left, ← Category.assoc,
      ← ordinalGroupoidRealizationBoundaryIso_hom_ι, Category.assoc, hB]
    change ordinalGroupoidAdjunction.homEquiv D.toSSet K (e.hom ≫ e.inv ≫ t) = a
    rw [Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    change yonedaEquiv (i ≫ yonedaEquiv
      (ordinalGroupoidAdjunction.homEquiv Δ[n] K (E.hom ≫ l))) = yonedaEquiv b
    rw [transpose_standard, hi]

private def reverseTuple (n : SimplexCategory) (d : SimplexCategoryᵒᵖ)
    (x : (ordinalGroupoidNerve.{u}.obj n).obj d) : (ordinalGroupoidNerve.{u}.obj n).obj d :=
  Codiscrete.functor fun k ↦ (x.obj k.rev).as

/-- Opposite of a codiscrete weight, fixing its objects and reversing its simplex operators. -/
@[no_expose]
def weightOppositeIso : ordinalGroupoidNerve.{u} ≅ ordinalGroupoidNerve.{u} ⋙ SSet.opFunctor :=
  NatIso.ofComponents (fun n ↦ NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ SSet.opObjEquiv.symm (reverseTuple n d x)
      invFun := fun x ↦ reverseTuple n d (SSet.opObjEquiv x)
      left_inv := fun x ↦ CategoryTheory.Functor.ext (fun k ↦ by
        change (x.obj k.rev.rev) = x.obj k
        rw [Fin.rev_rev])
      right_inv := fun x ↦ SSet.opObjEquiv.injective (CategoryTheory.Functor.ext (fun k ↦ by
        change ((SSet.opObjEquiv x).obj k.rev.rev) = (SSet.opObjEquiv x).obj k
        rw [Fin.rev_rev])) }) (fun {d e} θ ↦ by
          apply ConcreteCategory.hom_ext
          intro x
          apply SSet.opObjEquiv.injective
          exact CategoryTheory.Functor.ext (fun k ↦ by
            change x.obj (θ.unop.toOrderHom k.rev) =
              x.obj (((SimplexCategory.rev.map θ.unop).toOrderHom k).rev)
            rw [SimplexCategory.rev_map_apply, Fin.rev_rev])))
    (fun {n m} θ ↦ by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro x
      apply SSet.opObjEquiv.injective
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl))

/-- The weight opposite leaves each represented vertex in its original position. -/
theorem weightOppositeIso_vertex (n : SimplexCategory) (x : (ordinalGroupoidNerve.{u}.obj n) _⦋0⦌) :
    SSet.opObjEquiv ((weightOppositeIso.hom.app n).app (op ⦋0⦌) x) = x :=
  CategoryTheory.Functor.ext (fun k ↦ by
    change x.obj k.rev = x.obj k
    rw [Fin.eq_zero k, Fin.eq_zero ((0 : Fin 1).rev)])

open EnrichedCategory MonoidalCategory Functor.LaxMonoidal

noncomputable scoped instance singularMonoidal : ordinalGroupoidSingular.{u}.Monoidal := by
  let := ordinalGroupoidAdjunction.{u}.rightAdjoint_preservesLimits
  exact Functor.Monoidal.ofChosenFiniteProducts _

/-- The native small quasicategories enriched in the singulars of their native Kan Hom objects. -/
noncomputable abbrev singularSimplicial : SmallSimplicialCategory.{u + 1} :=
  EnrichedCat.of SSet.{u + 1} (TransportEnrichment ordinalGroupoidSingular.{u + 1} SmallQuasicategory.{u})

/-- Restriction is the identity on the original objects and restricts their actual Hom objects. -/
noncomputable def restrictEnriched : singularSimplicial.{u} ⟶ catInfinitySimplicial.{u} where
  obj C := (show SmallQuasicategory from C)
  map C D := restrict.app ((show SmallQuasicategory.{u} from C) ⟶[SSet.{u + 1}]
    (show SmallQuasicategory from D))
  map_id C := by
    let C₀ : SmallQuasicategory.{u} := C
    change ε ordinalGroupoidSingular ≫ ordinalGroupoidSingular.map (eId SSet.{u + 1} C₀) ≫
      restrict.app _ = eId SSet.{u + 1} C₀
    rw [restrict.naturality, ← Category.assoc, NatTrans.IsMonoidal.unit]
    exact Category.id_comp _
  map_comp C D E := by
    let C₀ : SmallQuasicategory.{u} := C
    let D₀ : SmallQuasicategory.{u} := D
    let E₀ : SmallQuasicategory.{u} := E
    let A := C₀ ⟶[SSet.{u + 1}] D₀
    let B := D₀ ⟶[SSet.{u + 1}] E₀
    change (μ ordinalGroupoidSingular A B ≫ ordinalGroupoidSingular.map
      (eComp SSet.{u + 1} C₀ D₀ E₀)) ≫ restrict.app _ =
        (restrict.app A ⊗ₘ restrict.app B) ≫ eComp SSet.{u + 1} C₀ D₀ E₀
    rw [Category.assoc, restrict.naturality, ← Category.assoc, NatTrans.IsMonoidal.tensor]
    rw [Category.assoc]
    congr 1

/-- The coherent nerve of the same small quasicategories with ordinal-groupoid Hom weights. -/
noncomputable abbrev singularCatInfinity : SSet.{u + 1} := simplicialNerveFunctor.obj singularSimplicial.{u}

/-- Restriction to the original Cat∞ classifier. -/
@[no_expose]
noncomputable def restrictNerve : singularCatInfinity.{u} ⟶ catInfinity.{u} :=
  simplicialNerveFunctor.map restrictEnriched.{u}

/-- The map to the original nerve lifts along every monomorphism of simplicial bases. -/
theorem restrictNerve_rlp_monomorphisms : (monomorphisms SSet.{u + 1}).rlp restrictNerve.{u} :=
  JoyalBergner.nerve_rlp_monomorphisms _ ((JoyalBergner.bergnerGenerators_rlp_iff _).2
    ⟨fun C ↦ ⟨(show singularSimplicial from C), rfl⟩, fun C D ↦
      restrict_rlp_monomorphisms ((show SmallQuasicategory.{u} from C) ⟶[SSet.{u + 1}]
        (show SmallQuasicategory from D))⟩)

/-- Lift a classifier on an arbitrary simplicial base, with a prescribed lift on any sub-base. -/
theorem exists_lift {A S : SSet.{u + 1}} (i : A ⟶ S) [Mono i]
    (a : A ⟶ singularCatInfinity.{u}) (χ : S ⟶ catInfinity.{u}) (w : a ≫ restrictNerve = i ≫ χ) :
    ∃ ℓ : S ⟶ singularCatInfinity.{u}, i ≫ ℓ = a ∧ ℓ ≫ restrictNerve = χ := by
  let sq : CommSq a i restrictNerve χ := ⟨w⟩
  obtain ⟨⟨l⟩⟩ := (restrictNerve_rlp_monomorphisms i inferInstance).sq_hasLift sq
  exact ⟨l.l, l.fac_left, l.fac_right⟩

/-! ### Objectwise opposition -/

noncomputable section

open MonoidalClosed CartesianMonoidalCategory

/-- Take the opposite of the original small quasicategory, in the same universe. -/
def smallOpposite (C : SmallQuasicategory.{u}) : SmallQuasicategory.{u} :=
  ⟨C.1.op, @LeanFormalizations.Quasicategories.quasicategory_op C.1 C.2⟩

private instance : PreservesLimits SSet.opFunctor.{u} :=
  SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits

private noncomputable instance : SSet.opFunctor.{u}.Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

private theorem oppositeTensor_app {A B : SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (a : A.op.obj d) (b : B.op.obj d) :
    opObjEquiv ((μ SSet.opFunctor A B).app d (a, b)) = (opObjEquiv a, opObjEquiv b) := by
  apply Prod.ext
  · exact congrArg (fun f ↦ opObjEquiv (f.app d (a, b))) (Functor.Monoidal.μ_fst SSet.opFunctor A B)
  · exact congrArg (fun f ↦ opObjEquiv (f.app d (a, b))) (Functor.Monoidal.μ_snd SSet.opFunctor A B)

private abbrev nativeHom (C D : SmallQuasicategory.{u}) := C ⟶[SSet.{u + 1}] D

private abbrev evalNative (C D : SmallQuasicategory.{u}) :=
  uncurry (catInfinity.homInclusion C D)

private abbrev expOpposite (C D : SmallQuasicategory.{u}) :
    (catInfinity.funSpace C D).op ⟶ catInfinity.funSpace (smallOpposite C) (smallOpposite D) :=
  (expComparison SSet.opFunctor (catInfinity.lift C)).app (catInfinity.lift D)

/-- Objectwise opposition sends the opposite of a native mapping space to the mapping
space of the opposite objects. -/
@[no_expose]
noncomputable def nativeHomOpposite (C D : SmallQuasicategory.{u}) :
    (C ⟶[SSet.{u + 1}] D).op ⟶ (smallOpposite C ⟶[SSet.{u + 1}] smallOpposite D) :=
  (equivalenceCoreLiftEquiv _ _).symm
      (SSet.opFunctor.map (catInfinity.homInclusion C D) ≫ expOpposite C D) ≫
    (catInfinity.homIsoEquivalenceCore (smallOpposite C) (smallOpposite D)).inv

private theorem nativeHomOpposite_inclusion (C D : SmallQuasicategory.{u}) :
    nativeHomOpposite C D ≫ catInfinity.homInclusion (smallOpposite C) (smallOpposite D) =
      SSet.opFunctor.map (catInfinity.homInclusion C D) ≫ expOpposite C D := by
  rw [nativeHomOpposite, Category.assoc, catInfinity.homIsoEquivalenceCore_inv_homInclusion]
  exact Subcomplex.lift_ι _ (range_le_equivalenceCore_of_kanComplex _)

private theorem evalNative_opposite (C D : SmallQuasicategory.{u}) :
    catInfinity.lift (smallOpposite C) ◁ nativeHomOpposite C D ≫
        evalNative (smallOpposite C) (smallOpposite D) =
      μ SSet.opFunctor (catInfinity.lift C) (nativeHom C D) ≫ SSet.opFunctor.map (evalNative C D) := by
  rw [← uncurry_natural_left, nativeHomOpposite_inclusion]
  change uncurry (SSet.opFunctor.map (catInfinity.homInclusion C D) ≫
    (expComparison SSet.opFunctor (catInfinity.lift C)).app (catInfinity.lift D)) = _
  rw [uncurry_natural_left, uncurry_expComparison]
  have hμ : inv (CartesianMonoidalCategory.prodComparison SSet.opFunctor (catInfinity.lift C) (catInfinity.funSpace C D)) =
      μ SSet.opFunctor (catInfinity.lift C) (catInfinity.funSpace C D) := by
    rw [Functor.Monoidal.μ_of_cartesianMonoidalCategory]
    apply IsIso.inv_eq_of_hom_inv_id
    rw [← prodComparisonIso_hom, Iso.hom_inv_id]
  rw [hμ]
  rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← SSet.opFunctor.map_comp, ← uncurry_eq]

private theorem evalNative_opposite_app (C D : SmallQuasicategory.{u})
    {d : SimplexCategoryᵒᵖ} (x : (catInfinity.lift C).op.obj d)
    (f : (nativeHom C D).op.obj d) :
    (evalNative (smallOpposite C) (smallOpposite D)).app d
        (x, (nativeHomOpposite C D).app d f) =
      opObjEquiv.symm ((evalNative C D).app d (opObjEquiv x, opObjEquiv f)) := by
  have h := congrArg (fun p ↦ p.app d (x, f)) (evalNative_opposite C D)
  change (evalNative (smallOpposite C) (smallOpposite D)).app d
      (x, (nativeHomOpposite C D).app d f) =
      (SSet.opFunctor.map (evalNative C D)).app d ((μ SSet.opFunctor _ _).app d (x, f)) at h
  rwa [SSet.opFunctor_map, oppositeTensor_app] at h

private theorem evalNative_id (C : SmallQuasicategory.{u}) {d : SimplexCategoryᵒᵖ}
    (x : (catInfinity.lift C).obj d) :
    (evalNative C C).app d (x, (eId SSet.{u + 1} C).app d PUnit.unit) = x := by
  have h := congrArg (fun p : 𝟙_ SSet.{u + 1} ⟶ catInfinity.funSpace C C ↦ uncurry p)
    (catInfinity.eId_homInclusion C)
  rw [uncurry_natural_left, MonoidalClosed.id_eq, uncurry_curry] at h
  exact congrArg (fun p : catInfinity.lift C ⊗ 𝟙_ SSet.{u + 1} ⟶ catInfinity.lift C ↦
    p.app d (x, PUnit.unit)) h

private theorem evalNative_comp (C D E : SmallQuasicategory.{u}) {d : SimplexCategoryᵒᵖ}
    (x : (catInfinity.lift C).obj d) (f : (nativeHom C D).obj d) (g : (nativeHom D E).obj d) :
    (evalNative C E).app d (x, (eComp SSet.{u + 1} C D E).app d (f, g)) =
      (evalNative D E).app d ((evalNative C D).app d (x, f), g) := by
  have h := congrArg (fun p : nativeHom C D ⊗ nativeHom D E ⟶ catInfinity.funSpace C E ↦ uncurry p)
    (catInfinity.eComp_homInclusion C D E)
  rw [uncurry_natural_left, uncurry_natural_left, MonoidalClosed.comp_eq,
    uncurry_curry, MonoidalClosed.compTranspose_eq] at h
  change _ = _ ≫ _ ≫ _ ≫ _ at h
  have hf := congrArg (fun p : catInfinity.lift C ⊗ (nativeHom C D ⊗ nativeHom D E) ⟶
    catInfinity.lift E ↦ p.app d (x, (f, g))) h
  change _ = ((ihom.ev (catInfinity.lift D)).app _).app d
    (((ihom.ev (catInfinity.lift C)).app _).app d
      (x, (catInfinity.homInclusion C D).app d f), (catInfinity.homInclusion D E).app d g) at hf
  simp only [evalNative, uncurry_eq]
  exact hf

private theorem nativeHom_ext {T : SSet.{u + 1}} {C D : SmallQuasicategory.{u}}
    {f g : T ⟶ nativeHom C D}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (x : (catInfinity.lift C).obj d) (t : T.obj d),
      (evalNative C D).app d (x, f.app d t) = (evalNative C D).app d (x, g.app d t)) :
    f = g := by
  apply (cancel_mono (catInfinity.homInclusion C D)).1
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_natural_left]
  ext d xt
  exact h d xt.1 xt.2

set_option backward.isDefEq.respectTransparency false in
private theorem nativeHomOpposite_id (C : SmallQuasicategory.{u}) :
    (ε SSet.opFunctor ≫ SSet.opFunctor.map (eId SSet.{u + 1} C)) ≫ nativeHomOpposite C C =
      eId SSet.{u + 1} (smallOpposite C) := by
  apply nativeHom_ext
  intro d x t
  have ht : t = PUnit.unit := Subsingleton.elim (α := PUnit) _ _
  subst t
  change (evalNative (smallOpposite C) (smallOpposite C)).app d
    (x, (nativeHomOpposite C C).app d
      ((SSet.opFunctor.map (eId SSet.{u + 1} C)).app d ((ε SSet.opFunctor).app d PUnit.unit))) =
    (evalNative (smallOpposite C) (smallOpposite C)).app d
      (x, (eId SSet.{u + 1} (smallOpposite C)).app d PUnit.unit)
  rw [evalNative_opposite_app, SSet.opFunctor_map, Equiv.apply_symm_apply]
  rw [show opObjEquiv ((ε SSet.opFunctor).app d PUnit.unit) = PUnit.unit
    from Subsingleton.elim (α := PUnit) _ _, evalNative_id, evalNative_id, Equiv.symm_apply_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem nativeHomOpposite_comp (C D E : SmallQuasicategory.{u}) :
    (μ SSet.opFunctor (nativeHom C D) (nativeHom D E) ≫ SSet.opFunctor.map
      (eComp SSet.{u + 1} C D E)) ≫ nativeHomOpposite C E =
        (nativeHomOpposite C D ⊗ₘ nativeHomOpposite D E) ≫
          eComp SSet.{u + 1} (smallOpposite C) (smallOpposite D) (smallOpposite E) := by
  apply nativeHom_ext
  rintro d x ⟨f, g⟩
  change (evalNative (smallOpposite C) (smallOpposite E)).app d
    (x, (nativeHomOpposite C E).app d
      ((SSet.opFunctor.map (eComp SSet.{u + 1} C D E)).app d
        ((μ SSet.opFunctor _ _).app d (f, g)))) =
    (evalNative (smallOpposite C) (smallOpposite E)).app d
      (x, (eComp SSet.{u + 1} (smallOpposite C) (smallOpposite D) (smallOpposite E)).app d
        ((nativeHomOpposite C D).app d f, (nativeHomOpposite D E).app d g))
  rw [evalNative_opposite_app, SSet.opFunctor_map, Equiv.apply_symm_apply, oppositeTensor_app,
    evalNative_comp, evalNative_comp, evalNative_opposite_app, evalNative_opposite_app,
    Equiv.apply_symm_apply]

/-- Oppose the parameter by its vertex-fixing isomorphism and the map by simplicial opposition. -/
@[no_expose]
def singularOpposite : ordinalGroupoidSingular.{u} ⟶ SSet.opFunctor ⋙ ordinalGroupoidSingular.{u} where
  app K :=
    { app d := ↾fun f ↦ weightOppositeIso.hom.app d.unop ≫ SSet.opFunctor.map f
      naturality d e θ := by
        apply ConcreteCategory.hom_ext
        intro f
        change (ordinalGroupoidNerve.obj d.unop ⟶ K) at f
        change weightOppositeIso.hom.app e.unop ≫
            SSet.opFunctor.map (ordinalGroupoidNerve.map θ.unop ≫ f) =
          ordinalGroupoidNerve.map θ.unop ≫ weightOppositeIso.hom.app d.unop ≫ SSet.opFunctor.map f
        rw [SSet.opFunctor.map_comp]
        exact (weightOppositeIso.hom.naturality_assoc θ.unop _).symm }
  naturality K L g := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro f
    change (ordinalGroupoidNerve.obj d.unop ⟶ K) at f
    change weightOppositeIso.hom.app d.unop ≫ SSet.opFunctor.map (f ≫ g) =
      (weightOppositeIso.hom.app d.unop ≫ SSet.opFunctor.map f) ≫ SSet.opFunctor.map g
    rw [SSet.opFunctor.map_comp, Category.assoc]

/-- Oppose each native quasicategory and its groupoid-parametrized families. -/
def oppositeEnriched : singularSimplicial.{u} ⟶ singularSimplicial.{u} where
  obj C := (show singularSimplicial.{u} from smallOpposite (show SmallQuasicategory.{u} from C))
  map C D :=
    let C₀ : SmallQuasicategory.{u} := C
    let D₀ : SmallQuasicategory.{u} := D
    singularOpposite.app (C₀ ⟶[SSet.{u + 1}] D₀) ≫ ordinalGroupoidSingular.map (nativeHomOpposite C₀ D₀)
  map_id C := by
    let C₀ : SmallQuasicategory.{u} := C
    let G := ordinalGroupoidSingular.{u + 1}
    let O := SSet.opFunctor.{u + 1}
    change (ε G ≫ G.map (eId SSet.{u + 1} C₀)) ≫ singularOpposite.app _ ≫
        G.map (nativeHomOpposite C₀ C₀) = ε G ≫ G.map (eId SSet.{u + 1} (smallOpposite C₀))
    rw [Category.assoc, singularOpposite.naturality_assoc, ← Category.assoc,
      NatTrans.IsMonoidal.unit]
    change (ε G ≫ G.map (ε O)) ≫ G.map (O.map (eId SSet.{u + 1} C₀)) ≫
      G.map (nativeHomOpposite C₀ C₀) = _
    rw [Category.assoc, ← G.map_comp, ← G.map_comp, ← Category.assoc, nativeHomOpposite_id]
  map_comp C D E := by
    let C₀ : SmallQuasicategory.{u} := C
    let D₀ : SmallQuasicategory.{u} := D
    let E₀ : SmallQuasicategory.{u} := E
    let G := ordinalGroupoidSingular.{u + 1}
    let O := SSet.opFunctor.{u + 1}
    let A := nativeHom C₀ D₀
    let B := nativeHom D₀ E₀
    change (μ G A B ≫ G.map (eComp SSet.{u + 1} C₀ D₀ E₀)) ≫ singularOpposite.app _ ≫
        G.map (nativeHomOpposite C₀ E₀) =
      ((singularOpposite.app A ≫ G.map (nativeHomOpposite C₀ D₀)) ⊗ₘ
        (singularOpposite.app B ≫ G.map (nativeHomOpposite D₀ E₀))) ≫
        μ G _ _ ≫ G.map (eComp SSet.{u + 1} (smallOpposite C₀) (smallOpposite D₀) (smallOpposite E₀))
    rw [Category.assoc, singularOpposite.naturality_assoc, ← Category.assoc,
      NatTrans.IsMonoidal.tensor, ← tensorHom_comp_tensorHom_assoc,
      Functor.LaxMonoidal.μ_natural_assoc]
    change ((singularOpposite.app A ⊗ₘ singularOpposite.app B) ≫
      μ G (O.obj A) (O.obj B) ≫ G.map (μ O A B)) ≫
        G.map (O.map (eComp SSet.{u + 1} C₀ D₀ E₀)) ≫ G.map (nativeHomOpposite C₀ E₀) = _
    simp only [Category.assoc, ← G.map_comp, ← nativeHomOpposite_comp C₀ D₀ E₀]
    rfl

/-- Objectwise opposition acts covariantly on the base of the singular Cat∞ model. -/
@[no_expose]
def oppositeNerve : singularCatInfinity.{u} ⟶ singularCatInfinity.{u} :=
  simplicialNerveFunctor.map oppositeEnriched.{u}

/-- Read off the original small quasicategory at a vertex of the singular nerve. -/
@[no_expose]
def singularVertexEquiv : singularCatInfinity.{u} _⦋0⦌ ≃ SmallQuasicategory.{u} :=
  coherentNerveVertexEquiv singularSimplicial.{u}

/-- Restriction fixes the literal vertices of Cat∞. -/
theorem restrictNerve_vertex (x : singularCatInfinity.{u} _⦋0⦌) :
    catInfinity.vertexEquiv (restrictNerve.app (op ⦋0⦌) x) = singularVertexEquiv x :=
  coherentNerveVertexEquiv_naturality restrictEnriched x

/-- Opposition sends the vertex of a small quasicategory to its actual opposite. -/
theorem oppositeNerve_vertex (x : singularCatInfinity.{u} _⦋0⦌) :
    singularVertexEquiv (oppositeNerve.app (op ⦋0⦌) x) = smallOpposite (singularVertexEquiv x) :=
  coherentNerveVertexEquiv_naturality oppositeEnriched x

private theorem evalNative_point (C D : SmallQuasicategory.{u}) (f : C.1 ⟶ D.1)
    {d : SimplexCategoryᵒᵖ} (x : (catInfinity.lift C).obj d) :
    (evalNative C D).app d (x, (catInfinity.homPointEquiv C D f).app d PUnit.unit) =
      (SSet.uliftFunctor.{u + 1, u}.map f).app d x := by
  have h := congrArg (fun p : 𝟙_ SSet.{u + 1} ⟶ catInfinity.funSpace C D ↦ uncurry p)
    (catInfinity.homPointEquiv_homInclusion f)
  rw [uncurry_natural_left, curry', uncurry_curry] at h
  exact congrArg (fun p : catInfinity.lift C ⊗ 𝟙_ SSet.{u + 1} ⟶ catInfinity.lift D ↦
    p.app d (x, PUnit.unit)) h

set_option backward.isDefEq.respectTransparency false in
private theorem oppositePoint {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    (ε SSet.opFunctor ≫ SSet.opFunctor.map (catInfinity.homPointEquiv C D f)) ≫
      nativeHomOpposite C D =
      catInfinity.homPointEquiv (smallOpposite C) (smallOpposite D) (SSet.opFunctor.map f) := by
  apply nativeHom_ext
  intro d x t
  have ht : t = PUnit.unit := Subsingleton.elim (α := PUnit) _ _
  subst t
  change (evalNative (smallOpposite C) (smallOpposite D)).app d
    (x, (nativeHomOpposite C D).app d
      ((SSet.opFunctor.map (catInfinity.homPointEquiv C D f)).app d
        ((ε SSet.opFunctor).app d PUnit.unit))) =
    (evalNative (smallOpposite C) (smallOpposite D)).app d
      (x, (catInfinity.homPointEquiv (smallOpposite C) (smallOpposite D)
        (SSet.opFunctor.map f)).app d PUnit.unit)
  rw [evalNative_opposite_app, SSet.opFunctor_map, Equiv.apply_symm_apply]
  rw [show opObjEquiv ((ε SSet.opFunctor).app d PUnit.unit) = PUnit.unit
    from Subsingleton.elim (α := PUnit) _ _, evalNative_point, evalNative_point]
  rfl

private theorem nativeHomOpposite_vertex {C D : SmallQuasicategory.{u}}
    (x : (nativeHom C D) _⦋0⦌) :
    catInfinity.homVertexEquiv (smallOpposite C) (smallOpposite D)
      ((nativeHomOpposite C D).app (op ⦋0⦌) (opObjEquiv.symm x)) =
      SSet.opFunctor.map (catInfinity.homVertexEquiv C D x) := by
  let f := catInfinity.homVertexEquiv C D x
  have hx : (catInfinity.homPointEquiv C D f).app (op ⦋0⦌) PUnit.unit = x := by
    exact (catInfinity.homVertexEquiv C D).symm_apply_apply x
  have hf := congrArg (fun (p : 𝟙_ SSet.{u + 1} ⟶ nativeHom (smallOpposite C) (smallOpposite D)) ↦
    p.app (op ⦋0⦌) PUnit.unit) (oppositePoint f)
  apply (catInfinity.homVertexEquiv (smallOpposite C) (smallOpposite D)).symm.injective
  rw [Equiv.symm_apply_apply]
  change _ = (catInfinity.homPointEquiv (smallOpposite C) (smallOpposite D)
    (SSet.opFunctor.map f)).app _ PUnit.unit
  change (nativeHomOpposite C D).app _
    ((SSet.opFunctor.map (catInfinity.homPointEquiv C D f)).app _
      ((ε SSet.opFunctor).app _ PUnit.unit)) = _ at hf
  rw [SSet.opFunctor_map, show opObjEquiv ((ε SSet.opFunctor).app (op ⦋0⦌) PUnit.unit) =
    PUnit.unit from Subsingleton.elim (α := PUnit) _ _, hx] at hf
  exact hf

private theorem restrict_zero {K : SSet.{u}} (g : weight.{u} 0 ⟶ K) :
    (restrict.app K).app (op ⦋0⦌) g = g.app (op ⦋0⦌) (SSet.yonedaEquiv (weightSimplex 0)) :=
  SSet.yonedaEquiv_comp _ _

private theorem restrict_opposite_zero {C D : SmallQuasicategory.{u}} (g : weight.{u + 1} 0 ⟶ nativeHom C D) :
    (restrict.app (nativeHom (smallOpposite C) (smallOpposite D))).app (op ⦋0⦌)
      ((singularOpposite.app (nativeHom C D) ≫ ordinalGroupoidSingular.map (nativeHomOpposite C D)).app
        (op ⦋0⦌) g) =
    (nativeHomOpposite C D).app (op ⦋0⦌) (opObjEquiv.symm ((restrict.app (nativeHom C D)).app (op ⦋0⦌) g)) := by
  change (restrict.app _).app (op ⦋0⦌)
    (weightOppositeIso.hom.app ⦋0⦌ ≫ SSet.opFunctor.map g ≫ nativeHomOpposite C D) = _
  rw [restrict_zero, restrict_zero]
  let v := SSet.yonedaEquiv (weightSimplex.{u + 1} 0)
  change (nativeHomOpposite C D).app (op ⦋0⦌)
    ((SSet.opFunctor.map g).app (op ⦋0⦌) ((weightOppositeIso.hom.app ⦋0⦌).app (op ⦋0⦌) v)) =
    (nativeHomOpposite C D).app (op ⦋0⦌) (opObjEquiv.symm (g.app (op ⦋0⦌) v))
  rw [SSet.opFunctor_map, weightOppositeIso_vertex]

set_option maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual interval edge of any lift descends to the opposite of the original functor.
Both edges retain the direction from the source to the target. -/
theorem restrict_opposite_edge {C D : SmallQuasicategory.{u}}
    (e : CoherentNerveEdge (C := singularSimplicial.{u}) (show singularSimplicial.{u} from C)
      (show singularSimplicial.{u} from D)) :
    catInfinity.edgeEquiv (smallOpposite C) (smallOpposite D)
        ((e.map oppositeEnriched).map restrictEnriched) =
      SSet.opFunctor.map (catInfinity.edgeEquiv C D (e.map restrictEnriched)) := by
  change catInfinity.homVertexEquiv (smallOpposite C) (smallOpposite D)
    (coherentNerveEdgeEquiv _ _ ((e.map oppositeEnriched).map restrictEnriched)) =
    SSet.opFunctor.map (catInfinity.homVertexEquiv C D
      (coherentNerveEdgeEquiv _ _ (e.map restrictEnriched)))
  erw [coherentNerveEdgeEquiv_naturality restrictEnriched (e.map oppositeEnriched),
    coherentNerveEdgeEquiv_naturality oppositeEnriched e,
    coherentNerveEdgeEquiv_naturality restrictEnriched e]
  let g : weight.{u + 1} 0 ⟶ nativeHom C D := coherentNerveEdgeEquiv _ _ e
  change catInfinity.homVertexEquiv _ _
    ((restrict.app _).app (op ⦋0⦌)
      ((singularOpposite.app (nativeHom C D) ≫ ordinalGroupoidSingular.map (nativeHomOpposite C D)).app
        (op ⦋0⦌) g)) =
      SSet.opFunctor.map (catInfinity.homVertexEquiv C D ((restrict.app _).app (op ⦋0⦌) g))
  rw [restrict_opposite_zero, nativeHomOpposite_vertex]

private theorem exists_section :
    ∃ s : catInfinity.{u} ⟶ singularCatInfinity.{u}, s ≫ restrictNerve = 𝟙 _ := by
  obtain ⟨s, _, hs⟩ := exists_lift (initial.to catInfinity.{u}) (initial.to _)
    (𝟙 _) (initial.hom_ext _ _)
  exact ⟨s, hs⟩

private def sectionToSingular : catInfinity.{u} ⟶ singularCatInfinity.{u} :=
  Classical.choose exists_section

private theorem sectionToSingular_comp : sectionToSingular.{u} ≫ restrictNerve = 𝟙 _ :=
  Classical.choose_spec exists_section

private theorem sectionToSingular_vertex (x : catInfinity.{u} _⦋0⦌) :
    singularVertexEquiv (sectionToSingular.app (op ⦋0⦌) x) = catInfinity.vertexEquiv x := by
  rw [← restrictNerve_vertex]
  exact congrArg (fun (p : catInfinity.{u} ⟶ catInfinity.{u}) ↦
    catInfinity.vertexEquiv (p.app (op ⦋0⦌) x)) sectionToSingular_comp

/-- A simplicial representative of objectwise opposition on the original Cat∞. -/
@[no_expose]
def objectwiseOpposite : catInfinity.{u} ⟶ catInfinity.{u} :=
  sectionToSingular ≫ oppositeNerve ≫ restrictNerve

/-- The vertex of the original opposite quasicategory, in the original classifier. -/
theorem objectwiseOpposite_vertex (x : catInfinity.{u} _⦋0⦌) :
    catInfinity.vertexEquiv (objectwiseOpposite.app (op ⦋0⦌) x) =
      smallOpposite (catInfinity.vertexEquiv x) := by
  change catInfinity.vertexEquiv
    (restrictNerve.app (op ⦋0⦌) (oppositeNerve.app (op ⦋0⦌) (sectionToSingular.app (op ⦋0⦌) x))) = _
  rw [restrictNerve_vertex, oppositeNerve_vertex, sectionToSingular_vertex]

private def liftEdge {C D : SmallQuasicategory.{u}}
    (e : CoherentNerveEdge (C := catInfinitySimplicial.{u}) C D) :
    CoherentNerveEdge (C := singularSimplicial.{u}) (show singularSimplicial.{u} from C)
      (show singularSimplicial.{u} from D) :=
  ⟨e.val ≫ sectionToSingular, by
    constructor
    · rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact (sectionToSingular_vertex _).trans e.property.1
    · rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact (sectionToSingular_vertex _).trans e.property.2⟩

/-- The original interval edge postcomposed with objectwise opposition, with its literal endpoints. -/
@[no_expose]
def oppositeEdge {C D : SmallQuasicategory.{u}} (e : CoherentNerveEdge (C := catInfinitySimplicial.{u}) C D) :
    CoherentNerveEdge (C := catInfinitySimplicial.{u}) (smallOpposite C) (smallOpposite D) :=
  ((liftEdge e).map oppositeEnriched).map restrictEnriched

@[simp]
theorem oppositeEdge_val {C D : SmallQuasicategory.{u}}
    (e : CoherentNerveEdge (C := catInfinitySimplicial.{u}) C D) :
    (oppositeEdge e).val = e.val ≫ objectwiseOpposite := by
  change ((e.val ≫ sectionToSingular) ≫ oppositeNerve) ≫ restrictNerve = _
  simp only [objectwiseOpposite, Category.assoc]

/-- The comparison applies opposition to the actual map of original apex objects. -/
theorem oppositeEdge_edgeEquiv {C D : SmallQuasicategory.{u}}
    (e : CoherentNerveEdge (C := catInfinitySimplicial.{u}) C D) :
    catInfinity.edgeEquiv (smallOpposite C) (smallOpposite D) (oppositeEdge e) =
      SSet.opFunctor.map (catInfinity.edgeEquiv C D e) := by
  have h : (liftEdge e).map restrictEnriched = e := by
    apply Subtype.ext
    change (e.val ≫ sectionToSingular) ≫ restrictNerve = e.val
    rw [Category.assoc, sectionToSingular_comp, Category.comp_id]
  simpa only [oppositeEdge, h] using restrict_opposite_edge (liftEdge e)

/-! ### Comparison with the ambient classifier -/

/-- Objectwise opposition expressed in the ambient opposite model used by the Book classifier. -/
@[no_expose]
def ambientObjectwiseOpposite :
    ambientOppositeCatInfinity.{u} ⟶ ambientOppositeCatInfinity.{u} :=
  catInfinity.oppositeIso.inv ≫ SSet.opFunctor.map objectwiseOpposite ≫ catInfinity.oppositeIso.hom

/-- Objectwise opposition in the ambient model commutes with reversing the original classifier. -/
theorem ambientObjectwiseOpposite_comp {S : SSet.{u + 1}} (χ : S ⟶ catInfinity.{u}) :
    SSet.opFunctor.map (χ ≫ objectwiseOpposite) ≫ catInfinity.oppositeIso.hom =
      (SSet.opFunctor.map χ ≫ catInfinity.oppositeIso.hom) ≫ ambientObjectwiseOpposite := by
  rw [SSet.opFunctor.map_comp, ambientObjectwiseOpposite]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The ambient vertex is the formal opposite-category label of the original
small quasicategory after simplicial opposition. -/
theorem ambientObjectwiseOpposite_vertex (x : catInfinity.{u} _⦋0⦌) :
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (ambientObjectwiseOpposite.app (op ⦋0⦌)
        (catInfinity.oppositeIso.hom.app (op ⦋0⦌) (opObjEquiv.symm x))) =
      op (smallOpposite (catInfinity.vertexEquiv x)) := by
  have h : catInfinity.oppositeIso.{u}.hom ≫ ambientObjectwiseOpposite =
      SSet.opFunctor.map objectwiseOpposite ≫ catInfinity.oppositeIso.hom := by
    simp only [ambientObjectwiseOpposite, Iso.hom_inv_id_assoc]
  have hx := congrArg (fun (p : catInfinity.{u}.op ⟶ ambientOppositeCatInfinity.{u}) ↦
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
      (p.app (op ⦋0⦌) (opObjEquiv.symm x))) h
  refine hx.trans ?_
  change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
    (catInfinity.oppositeIso.hom.app (op ⦋0⦌)
      ((SSet.opFunctor.map objectwiseOpposite).app (op ⦋0⦌) (opObjEquiv.symm x))) = _
  rw [SSet.opFunctor_map, Equiv.apply_symm_apply, catInfinity.oppositeIso_vertex, objectwiseOpposite_vertex]

/-- The same interval edge after passage through the native nerve-opposite isomorphism. -/
theorem oppositeEdge_ambient {C D : SmallQuasicategory.{u}}
    (e : CoherentNerveEdge (C := catInfinitySimplicial.{u}) C D) :
    opEdgeMap (oppositeEdge e).val ≫ catInfinity.oppositeIso.hom =
      (opEdgeMap e.val ≫ catInfinity.oppositeIso.hom) ≫ ambientObjectwiseOpposite := by
  rw [oppositeEdge_val]
  simpa only [opEdgeMap, Category.assoc] using
    congrArg ((stdSimplex.opIso.{u + 1} ⦋1⦌).inv ≫ ·) (ambientObjectwiseOpposite_comp e.val)

private theorem yoneda_opVertexMap {K : SSet.{u}} (v : (Δ[0] : SSet.{u}) ⟶ K) :
    SSet.yonedaEquiv (opVertexMap v) = opObjEquiv.symm (SSet.yonedaEquiv v) := by
  have h : opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso.{u} ⦋0⦌).inv) =
      SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
    apply stdSimplex.ext
    intro i
    fin_cases i
    rfl
  rw [opVertexMap, SSet.yonedaEquiv_comp, SSet.opFunctor_map, h]
  rfl

/-- The opposed functor as the ambient classifier's actual edge from the
opposite target label to the opposite source label. -/
@[no_expose]
def ambientOppositeEdge {C D : SmallQuasicategory.{u}}
    (e : CoherentNerveEdge (C := catInfinitySimplicial.{u}) C D) :
    CoherentNerveEdge (C := ambientOppositeQuasicategories.{u})
      (op (smallOpposite D)) (op (smallOpposite C)) := by
  let v := oppositeEdge e
  have h (i : Fin 2) :
      coherentNerveVertexEquiv ambientOppositeQuasicategories
        (SSet.yonedaEquiv (stdSimplex.δ i ≫ (opEdgeMap v.val ≫ catInfinity.oppositeIso.hom))) =
      op (catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ v.val))) := by
    rw [← Category.assoc, opEdgeMap_endpoint, SSet.yonedaEquiv_comp,
      yoneda_opVertexMap, catInfinity.oppositeIso_vertex]
  exact ⟨opEdgeMap v.val ≫ catInfinity.oppositeIso.hom,
    (h 1).trans (congrArg op v.property.2), (h 0).trans (congrArg op v.property.1)⟩

/-- The opposed moving edge is the native ambient edge postcomposed with objectwise opposition. -/
theorem ambientOppositeEdge_val {C D : SmallQuasicategory.{u}}
    (e : CoherentNerveEdge (C := catInfinitySimplicial.{u}) C D) :
    (ambientOppositeEdge e).val =
      (opEdgeMap e.val ≫ catInfinity.oppositeIso.hom) ≫ ambientObjectwiseOpposite :=
  oppositeEdge_ambient e

end

end HigherToposTheory.CatInfinityObjectwiseOpposite
