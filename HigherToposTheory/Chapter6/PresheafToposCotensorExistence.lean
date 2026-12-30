module

public import HigherToposTheory.Chapter6.PresheafToposCotensors
public import HigherToposTheory.Chapter6.PresheafRightAdjoints
import HigherToposTheory.Chapter6.ColimitCompletion
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.ToposFibrations
import all HigherToposTheory.Chapter6.AlgebraicMorphismCategories
import all HigherToposTheory.Chapter6.PresheafToposCotensors

/-!
# Cotensors of presheaf ∞-topoi over small ∞-categories

This module proves the presheaf case of
[HTT Proposition 6.3.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=632)
(April 9, 2017, printed p. 614): for any small quasicategory `D` admitting finite limits
(`AdmitsFiniteColimits D.op`) and any small quasicategory `C`, the presheaf ∞-topos
`X = PresheafAmbient.presheaves.{u, v} D` admits a cotensor `M = PresheafAmbient.presheaves.{u, v} D'`
with a functor `e : ambientSmall.{u, v} C ⟶ geometricMorphisms M X` satisfying
`IsToposCotensor.{u, v} e`, together with its paired algebraic family
`eL : (ambientSmall.{u, v} C).op ⟶ algebraicMorphisms X M`.

Following the printed proof, `D'` and `e₀ : D × Cᵒᵖ ⟶ D'` come from HTT Lemma 6.3.4.2
(`ColimitCompletion.smallColimitCompletionStatement` via
`PresheafToposCotensors.exists_ambientLevelwiseLexCompletion`), and the universal property
is checked on algebraic morphisms (`isToposCotensor_iff_algebraicPrecomposition`) using
HTT Theorem 5.1.5.6 and Proposition 6.1.5.2 (`categoricalEquivalences_algebraicYonedaRestriction`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open HigherToposTheory.AdjointFunctorCategories
open HigherToposTheory.PresheafToposCotensors
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

namespace PresheafToposCotensors

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### General homotopy and equivalence helpers -/

/-- A categorical equivalence between quasicategories admits a homotopy inverse. -/
theorem exists_homotopyInverse {A B : SSet.{w}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} (hf : SSet.categoricalEquivalences f) :
    ∃ g : B ⟶ A, AreHomotopic (f ≫ g) (𝟙 A) ∧ AreHomotopic (g ≫ f) (𝟙 B) := by
  obtain ⟨g, h₁, h₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf
  exact ⟨g, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂⟩

/-- Postcomposition by a categorical equivalence on `Fun(K, -)` is a categorical equivalence. -/
theorem categoricalEquivalences_ihom_map {K A B : SSet.{w}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} (hf : SSet.categoricalEquivalences f) :
    SSet.categoricalEquivalences ((ihom K).map f) :=
  (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    (SimplicialMap.IsCategoricalEquivalence.functorSimplicialSet_postcomp
      ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).2 hf) K)

/-- `categoricalEquivalences` is invariant under homotopy of functors between quasicategories. -/
theorem categoricalEquivalences_iff_of_areHomotopic' {A B : SSet.{w}}
    [A.Quasicategory] [B.Quasicategory] {f g : A ⟶ B} (h : AreHomotopic f g) :
    SSet.categoricalEquivalences f ↔ SSet.categoricalEquivalences g :=
  categoricalEquivalences_iff_of_areHomotopic h

/-- Uncurrying preserves homotopy of functors `K ⟶ Fun(A, B)`. -/
theorem areHomotopic_uncurry {A K B : SSet.{w}} [B.Quasicategory]
    {g₁ g₂ : K ⟶ (ihom A).obj B} (h : AreHomotopic g₁ g₂) :
    AreHomotopic (uncurry g₁) (uncurry g₂) := by
  let : ((ihom A).obj B).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom K).obj ((ihom A).obj B)).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom (A ⊗ K)).obj B).Quasicategory := functorSimplicialSet_quasicategory _ _
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h ⊢
  obtain ⟨e⟩ := h
  have h₁ : (ihomUncurry A K B).app (op ⦋0⦌) (functionSpaceVertexEquiv K ((ihom A).obj B) g₁) =
      functionSpaceVertexEquiv (A ⊗ K) B (uncurry g₁) := ihomUncurry_vertex g₁
  have h₂ : (ihomUncurry A K B).app (op ⦋0⦌) (functionSpaceVertexEquiv K ((ihom A).obj B) g₂) =
      functionSpaceVertexEquiv (A ⊗ K) B (uncurry g₂) := ihomUncurry_vertex g₂
  let F := mapHomotopyCategory (ihomUncurry A K B)
  have he : F.obj (HomotopyCategory.mk (functionSpaceVertexEquiv K ((ihom A).obj B) g₁)) ≅
      F.obj (HomotopyCategory.mk (functionSpaceVertexEquiv K ((ihom A).obj B) g₂)) :=
    F.mapIso e
  exact ⟨eqToIso (congrArg HomotopyCategory.mk h₁.symm) ≪≫ he ≪≫
    eqToIso (congrArg HomotopyCategory.mk h₂)⟩

/-- Two maps into a full subcategory of a quasicategory are homotopic if their composites
with the inclusion are homotopic. -/
theorem areHomotopic_of_comp_fullSubcategory_ι {A B : SSet.{w}} [B.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) {u v : A ⟶ (fullSubcategory B P : SSet.{w})}
    (h : AreHomotopic (u ≫ (fullSubcategory B P).ι) (v ≫ (fullSubcategory B P).ι)) :
    AreHomotopic u v := by
  let S := fullSubcategory B P
  let : (S : SSet.{w}).Quasicategory := fullSubcategory_quasicategory P
  let : ((ihom A).obj B).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom A).obj (S : SSet.{w})).Quasicategory := functorSimplicialSet_quasicategory _ _
  let i : (ihom A).obj (S : SSet.{w}) ⟶ (ihom A).obj B := (ihom A).map S.ι
  have hi_ff : SimplicialMap.IsFullyFaithful i := by
    let Q := fullSubcategory ((ihom A).obj B) (fun w ↦ ∀ a : A _⦋0⦌, P (HomotopyCategory.mk
      (((functionSpaceVertexEquiv A B).symm (HomotopyCategory.objEquiv w)).app (op ⦋0⦌) a)))
    let φ : (ihom A).obj (S : SSet.{w}) ⟶ (Q : SSet.{w}) :=
      Subcomplex.lift i (range_le_fullSubcategory_of_vertices _ i fun f ↦ by
        intro a
        let g := (functionSpaceVertexEquiv A (S : SSet.{w})).symm f
        have hf : f = functionSpaceVertexEquiv A _ g := (Equiv.apply_symm_apply _ _).symm
        have hiapp : i.app (op ⦋0⦌) f = functionSpaceVertexEquiv A B (g ≫ S.ι) := by
          rw [hf]
          exact functionSpaceVertexEquiv_post g S.ι
        change P (HomotopyCategory.mk
          (((functionSpaceVertexEquiv A B).symm (i.app (op ⦋0⦌) f)).app (op ⦋0⦌) a))
        rw [hiapp, Equiv.symm_apply_apply]
        exact (mem_fullSubcategory_obj_zero P _).1 (g.app (op ⦋0⦌) a).property)
    have hφ_ι : φ ≫ Q.ι = i := Subcomplex.lift_ι _ _
    let ψ : (Q : SSet.{w}) ⟶ (ihom A).obj (S : SSet.{w}) :=
      curry (Subcomplex.lift (uncurry Q.ι) (range_le_fullSubcategory_of_vertices P _ fun ⟨a, q⟩ ↦ by
        have hq := (mem_fullSubcategory_obj_zero _ _).1 q.property a
        change P (HomotopyCategory.mk ((uncurry Q.ι).app (op ⦋0⦌) (a, q)))
        rw [uncurry_app_vertex]
        exact hq))
    have hψ_ι : ψ ≫ i = Q.ι := by
      dsimp only [ψ, i]
      rw [← curry_natural_right, Subcomplex.lift_ι, curry_uncurry]
    have : IsIso φ := ⟨ψ, by
      apply (cancel_mono i).1
      rw [Category.assoc, hψ_ι, hφ_ι, Category.id_comp], by
      apply (cancel_mono Q.ι).1
      rw [Category.assoc, hφ_ι, hψ_ι, Category.id_comp]⟩
    rw [← hφ_ι]
    exact isFullyFaithful_comp_of φ Q.ι
      ((SimplicialMap.isGeometricEquivalence_iff φ).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso φ)).1
      (isFullyFaithful_fullSubcategory_ι _)
  obtain ⟨ff⟩ := hi_ff.ordinary
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h ⊢
  obtain ⟨e⟩ := h
  have hu : i.app (op ⦋0⦌) (functionSpaceVertexEquiv A (S : SSet.{w}) u) =
      functionSpaceVertexEquiv A B (u ≫ S.ι) := functionSpaceVertexEquiv_post u S.ι
  have hv : i.app (op ⦋0⦌) (functionSpaceVertexEquiv A (S : SSet.{w}) v) =
      functionSpaceVertexEquiv A B (v ≫ S.ι) := functionSpaceVertexEquiv_post v S.ι
  exact ⟨ff.preimageIso (eqToIso (congrArg HomotopyCategory.mk hu) ≪≫ e ≪≫
    eqToIso (congrArg HomotopyCategory.mk hv.symm))⟩

/-- A map into a full subcategory is a categorical equivalence if its composite with the
inclusion is fully faithful with essential image exactly the vertices of the full subcategory. -/
theorem categoricalEquivalences_lift_fullSubcategory {A B : SSet.{w}}
    [A.Quasicategory] [B.Quasicategory] (P : ObjectProperty B.HomotopyCategory)
    (f : A ⟶ (fullSubcategory B P : SSet.{w}))
    (hFF : SimplicialMap.IsFullyFaithful (f ≫ (fullSubcategory B P).ι))
    (hES : ∀ y : B _⦋0⦌, P (HomotopyCategory.mk y) →
      (mapHomotopyCategory (f ≫ (fullSubcategory B P).ι)).essImage (HomotopyCategory.mk y)) :
    SSet.categoricalEquivalences f := by
  let S := fullSubcategory B P
  let : (S : SSet.{w}).Quasicategory := fullSubcategory_quasicategory P
  have hf_ff : SimplicialMap.IsFullyFaithful f :=
    isFullyFaithful_of_comp_right f S.ι hFF (isFullyFaithful_fullSubcategory_ι P)
  obtain ⟨ffS⟩ := (isFullyFaithful_fullSubcategory_ι P).ordinary
  have hf_es : (mapHomotopyCategory f).EssSurj := ⟨fun z ↦ by
    induction z using HomotopyCategory.rec with
    | mk z =>
      have hz : P (HomotopyCategory.mk z.val) := (mem_fullSubcategory_obj_zero P _).1 z.property
      obtain ⟨x, ⟨e⟩⟩ := hES z.val hz
      refine ⟨x, ⟨ffS.preimageIso ?_⟩⟩
      have hmap : (mapHomotopyCategory S.ι).obj ((mapHomotopyCategory f).obj x) =
          (mapHomotopyCategory (f ≫ S.ι)).obj x := by
        induction x using HomotopyCategory.rec with
        | mk x => rfl
      exact eqToIso hmap ≪≫ e⟩
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).1
    ((SimplicialMap.isGeometricEquivalence_iff f).2 ⟨hf_ff, hf_es⟩)

/-! ### The presheaf case of HTT Proposition 6.3.4.9 -/

/-- **Presheaf case of HTT Proposition 6.3.4.9.** For a small quasicategory `D` admitting
finite limits (`AdmitsFiniteColimits D.op`) and a small quasicategory `C`, the presheaf
∞-topos `X = PresheafAmbient.presheaves.{u, v} D` admits a cotensor
`M = PresheafAmbient.presheaves.{u, v} D'` (for a small quasicategory `D'` with finite
limits) together with `e : ambientSmall.{u, v} C ⟶ geometricMorphisms M X`,
`eL : (ambientSmall.{u, v} C).op ⟶ algebraicMorphisms X M`, and a pairing `p` such that
`IsToposCotensor.{u, v} e` holds. -/
theorem exists_presheafToposCotensor (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) :
    ∃ (D' : SSet.{u}) (_ : D'.Quasicategory)
      (e : ambientSmall.{u, v} C ⟶
        (geometricMorphisms (PresheafAmbient.presheaves.{u, v} D')
          (PresheafAmbient.presheaves.{u, v} D) : SSet.{max (u + 1) v}))
      (eL : (ambientSmall.{u, v} C).op ⟶
        (algebraicMorphisms (PresheafAmbient.presheaves.{u, v} D)
          (PresheafAmbient.presheaves.{u, v} D') : SSet.{max (u + 1) v}))
      (p : (ambientSmall.{u, v} C).op ⟶
        Paired (PresheafAmbient.presheaves.{u, v} D) (PresheafAmbient.presheaves.{u, v} D')),
      AdmitsFiniteColimits D'.op ∧
      p ≫ leftEndpoint _ _ = eL ≫ algebraicToFunLeft _ _ ∧
      p ≫ rightEndpoint _ _ = SSet.opFunctor.map (e ≫ geometricToFunRight _ _) ∧
      IsToposCotensor.{u, v} e := by
  obtain ⟨D', hD'_qc, e₀, hD', he₀_lex, he₀_univ⟩ :=
    exists_ambientLevelwiseLexCompletion
      (ColimitCompletion.smallColimitCompletionStatement.{u, max (u + 1) v}) C D hD
  let : D'.Quasicategory := hD'_qc
  let X := PresheafAmbient.presheaves.{u, v} D
  let M := PresheafAmbient.presheaves.{u, v} D'
  let K := (ambientSmall.{u, v} C).op
  let aD := ambientSmall.{u, v} D
  let aD' := ambientSmall.{u, v} D'
  have hX : IsInfinityTopos.{u, v} X := InfinityToposIsSemitopos.isInfinityTopos_presheaves D
  have hM : IsInfinityTopos.{u, v} M := InfinityToposIsSemitopos.isInfinityTopos_presheaves D'
  let : X.Quasicategory := hX.quasicategory
  let : M.Quasicategory := hM.quasicategory
  let : aD.Quasicategory := (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff D).2 inferInstance)
  let : aD'.Quasicategory := (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff D').2 inferInstance)
  let : ((ihom aD).obj M).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (algebraicMorphisms X M : SSet.{max (u + 1) v}).Quasicategory :=
    algebraicMorphisms_quasicategory X M
  let : (leftExactFunctionSpace aD M : SSet.{max (u + 1) v}).Quasicategory :=
    fullSubcategory_quasicategory _
  -- Step 1: Curried levelwise-left-exact map `f₀ : K ⟶ Lex(aD, M)` representing `e₀ ≫ yoneda D'`.
  let jD : aD ⟶ X := PresheafAmbient.yoneda.{u, v} D
  let jD' : aD' ⟶ M := PresheafAmbient.yoneda.{u, v} D'
  have hjD'_lex : IsLeftExact jD' := isLeftExact_yoneda hD'
  let f₀ : K ⟶ (leftExactFunctionSpace aD M : SSet.{max (u + 1) v}) :=
    Subcomplex.lift (curry (e₀ ≫ jD')) (range_le_fullSubcategory_of_vertices _ _ fun k ↦ by
      change IsLeftExact ((functionSpaceVertexEquiv aD M).symm
        ((curry (e₀ ≫ jD')).app (op ⦋0⦌) k))
      rw [curry_app_vertex, Equiv.symm_apply_apply, ← Category.assoc]
      exact (he₀_lex k).comp hjD'_lex)
  have hf₀_ι : f₀ ≫ (leftExactFunctionSpace aD M).ι = curry (e₀ ≫ jD') := Subcomplex.lift_ι _ _
  -- Step 2: Lift `f₀` along the categorical equivalence `algebraicYonedaRestriction hD M`.
  obtain ⟨ψ, -, hψ_right⟩ := exists_homotopyInverse
    (categoricalEquivalences_algebraicYonedaRestriction hD hM)
  let eL : K ⟶ (algebraicMorphisms X M : SSet.{max (u + 1) v}) := f₀ ≫ ψ
  have heL_restr : AreHomotopic (eL ≫ (algebraicMorphisms X M).ι ≫ (pre jD).app M)
      (curry (e₀ ≫ jD')) := by
    have h1 : eL ≫ (algebraicMorphisms X M).ι ≫ (pre jD).app M =
        (f₀ ≫ (ψ ≫ algebraicYonedaRestriction hD M)) ≫ (leftExactFunctionSpace aD M).ι := by
      have hι : (algebraicMorphisms X M).ι ≫ (pre jD).app M =
          algebraicYonedaRestriction hD M ≫ (leftExactFunctionSpace aD M).ι :=
        (algebraicYonedaRestriction_ι hD M).symm
      rw [hι]
      simp only [eL, Category.assoc]
    have h2 : (f₀ ≫ 𝟙 _) ≫ (leftExactFunctionSpace aD M).ι = curry (e₀ ≫ jD') := by
      rw [Category.comp_id, hf₀_ι]
    rw [h1, ← h2]
    exact (hψ_right.comp_left f₀).comp_right (leftExactFunctionSpace aD M).ι
  have hUn : AreHomotopic
      (uncurry (eL ≫ (algebraicMorphisms X M).ι ≫ (pre jD).app M)) (e₀ ≫ jD') := by
    have h := areHomotopic_uncurry heL_restr
    rwa [uncurry_curry] at h
  -- Step 3: Pair `eL` with a geometric family `e : ambientSmall C ⟶ Fun_*(M, X)`.
  obtain ⟨e, p, hpL, hpR⟩ := exists_paired_of_algebraic eL
  refine ⟨D', hD'_qc, e, eL, p, hD', hpL, hpR, ?_⟩
  -- Step 4: Verify `IsToposCotensor e` via `isToposCotensor_iff_algebraicPrecomposition`.
  rw [isToposCotensor_iff_algebraicPrecomposition e eL p hpL hpR]
  intro Y _ hY
  let : (algebraicMorphisms M Y : SSet.{max (u + 1) v}).Quasicategory :=
    algebraicMorphisms_quasicategory M Y
  let : (algebraicMorphisms X Y : SSet.{max (u + 1) v}).Quasicategory :=
    algebraicMorphisms_quasicategory X Y
  let : ((ihom K).obj (algebraicMorphisms X Y : SSet.{max (u + 1) v})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : (leftExactFunctionSpace aD Y : SSet.{max (u + 1) v}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (leftExactFunctionSpace aD' Y : SSet.{max (u + 1) v}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : ((ihom K).obj (leftExactFunctionSpace aD Y : SSet.{max (u + 1) v})).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (aD ⊗ K)).obj Y).Quasicategory := functorSimplicialSet_quasicategory _ _
  let lw := levelwiseSub aD K Y IsLeftExact
  let : (lw : SSet.{max (u + 1) v}).Quasicategory := fullSubcategory_quasicategory _
  -- Four sides of the homotopy-commutative square:
  let top := algebraicPrecomposition eL Y
  let right : (ihom K).obj (algebraicMorphisms X Y : SSet.{max (u + 1) v}) ⟶
      (lw : SSet.{max (u + 1) v}) :=
    (ihom K).map (algebraicYonedaRestriction hD Y) ≫ (curryFullIso aD K Y IsLeftExact).inv
  let left := algebraicYonedaRestriction hD' Y
  let bot : (leftExactFunctionSpace aD' Y : SSet.{max (u + 1) v}) ⟶ (lw : SSet.{max (u + 1) v}) :=
    Subcomplex.lift ((leftExactFunctionSpace aD' Y).ι ≫ (pre e₀).app Y)
      (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
        intro k
        let g := (functionSpaceVertexEquiv aD' Y).symm x.val
        have hx_lex : IsLeftExact g := (mem_fullSubcategory_obj_zero _ _).1 x.property
        have hval : ((leftExactFunctionSpace aD' Y).ι ≫ (pre e₀).app Y).app (op ⦋0⦌) x =
            functionSpaceVertexEquiv (aD ⊗ K) Y (e₀ ≫ g) := by
          change ((pre e₀).app Y).app (op ⦋0⦌) x.val = _
          rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv aD' Y) x.val,
            ← functionSpaceVertexEquiv_pre]
        change IsLeftExact (lift (𝟙 aD) (SSet.const k) ≫
          (functionSpaceVertexEquiv (aD ⊗ K) Y).symm
            (((leftExactFunctionSpace aD' Y).ι ≫ (pre e₀).app Y).app (op ⦋0⦌) x))
        rw [hval, Equiv.symm_apply_apply, ← Category.assoc]
        exact (he₀_lex k).comp hx_lex)
  have hbot_ι : bot ≫ lw.ι = (leftExactFunctionSpace aD' Y).ι ≫ (pre e₀).app Y :=
    Subcomplex.lift_ι _ _
  -- Left, right, and bottom edges are categorical equivalences:
  have hleft_eq : SSet.categoricalEquivalences left :=
    categoricalEquivalences_algebraicYonedaRestriction hD' hY
  have hright_eq : SSet.categoricalEquivalences right :=
    SSet.categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_ihom_map (categoricalEquivalences_algebraicYonedaRestriction hD hY))
      (SSet.categoricalEquivalences.of_isIso _)
  have hbot_eq : SSet.categoricalEquivalences bot := by
    obtain ⟨hFF₀, hES₀⟩ := he₀_univ Y hY.admitsFiniteColimits_op
    refine categoricalEquivalences_lift_fullSubcategory _ bot (by rwa [hbot_ι]) ?_
    intro y hy
    rw [hbot_ι]
    let f := (functionSpaceVertexEquiv (aD ⊗ K) Y).symm y
    have hy' : y = functionSpaceVertexEquiv (aD ⊗ K) Y f := (Equiv.apply_symm_apply _ _).symm
    rw [hy']
    exact (hES₀ f).2 fun k ↦ hy k
  -- Commutativity up to homotopy: `top ≫ right ~ left ≫ bot`.
  have hcomm_ι : AreHomotopic ((top ≫ right) ≫ lw.ι) ((left ≫ bot) ≫ lw.ι) := by
    have hLHS : (top ≫ right) ≫ lw.ι =
        (algebraicMorphisms M Y).ι ≫
          (pre (uncurry (eL ≫ (algebraicMorphisms X M).ι ≫ (pre jD).app M))).app Y := by
      dsimp only [top, right]
      rw [Category.assoc, Category.assoc]
      change algebraicPrecomposition eL Y ≫
        (ihom K).map (algebraicYonedaRestriction hD Y) ≫
        curryFullInv aD K Y IsLeftExact ≫ lw.ι = _
      rw [curryFullInv_ι, ← Category.assoc ((ihom K).map _), ← CategoryTheory.Functor.map_comp]
      change algebraicPrecomposition eL Y ≫
        (ihom K).map (algebraicYonedaRestriction hD Y ≫ (leftExactFunctionSpace aD Y).ι) ≫
        ihomUncurry aD K Y = _
      rw [algebraicYonedaRestriction_ι]
      exact algebraicPrecomposition_restrict eL Y jD
    have hRHS : (left ≫ bot) ≫ lw.ι =
        (algebraicMorphisms M Y).ι ≫ (pre (e₀ ≫ jD')).app Y := by
      dsimp only [left]
      rw [Category.assoc, hbot_ι, ← Category.assoc, algebraicYonedaRestriction_ι, Category.assoc]
      change (algebraicMorphisms M Y).ι ≫ ((pre jD').app Y ≫ (pre e₀).app Y) = _
      rw [← NatTrans.comp_app, ← pre_map]
    rw [hLHS, hRHS]
    exact (areHomotopic_pre_app hUn Y).comp_left (algebraicMorphisms M Y).ι
  have hcomm : AreHomotopic (top ≫ right) (left ≫ bot) :=
    areHomotopic_of_comp_fullSubcategory_ι _ hcomm_ι
  have htop_right : SSet.categoricalEquivalences (top ≫ right) :=
    (categoricalEquivalences_iff_of_areHomotopic' hcomm).2
      (SSet.categoricalEquivalences.comp_mem _ _ hleft_eq hbot_eq)
  exact SSet.categoricalEquivalences.of_postcomp top right hright_eq htop_right

end

end PresheafToposCotensors

end HigherToposTheory
