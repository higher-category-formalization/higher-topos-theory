module

public import HigherToposTheory.Chapter1.GeometricKanLifting
public import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import HigherToposTheory.Chapter2.SimplicialFactorizations
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# A criterion for simplicial model compatibility

[HTT Proposition A.3.1.7, pp. 852–854](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=870).
We use Mathlib's parametrized adjunctions for the actual tensor,
enriched-hom and cotensor maps. The vertex used for each horn is its omitted
vertex. All the faces in the horn contain it, and their intersections are
faces, so finite gluing gives the comparison with the point. The tensor–hom
adjunction then transports the lifting class, including its transfinite
closure.

For the object variable it suffices by Brown factorization to treat trivial
cofibrations. We compare the actual successive skeletal attachments by
lifting on the base and then on the relative tensor of the attaching leg.
The sequential colimit of the skeleta gives the full tensor comparison, so
only countable filtered-colimit stability is needed. These lifts supply the
pushout comparisons used in the criterion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor HomotopicalAlgebra Limits MorphismProperty
open Opposite MonoidalCategory MonoidalClosed SSet
open scoped Simplicial

namespace HigherToposTheory

universe s v u

noncomputable section

variable {C : Type u} [Category.{v} C] [EnrichedOrdinaryCategory SSet.{s} C]

/-- Chosen tensors and cotensors in a simplicially enriched ordinary category.
The two parametrized adjunctions use the given enriched-hom functor. The
enriched universal maps are induced by composition with the tensor unit and
cotensor evaluation, respectively. -/
structure SimplicialTensorCotensor where
  tensor : C ⥤ SSet.{s} ⥤ C
  cotensor : SSet.{s}ᵒᵖ ⥤ C ⥤ C
  tensorHom : tensor ⊣₂ eHomFunctor SSet.{s} C
  tensorCotensor : tensor.flip ⊣₂ cotensor
  isIso_tensor (X Y : C) (K : SSet.{s}) :
    IsIso (curry ((((tensorHom.adj X).unit.app K) ⊗ₘ
      𝟙 (((tensor.obj X).obj K) ⟶[SSet.{s}] Y)) ≫
        eComp SSet.{s} X ((tensor.obj X).obj K) Y))
  isIso_cotensor (X Y : C) (K : SSet.{s}) :
    IsIso (curry ((β_ K (X ⟶[SSet.{s}] (cotensor.obj (op K)).obj Y)).hom ≫
      (X ⟶[SSet.{s}] (cotensor.obj (op K)).obj Y) ◁
        tensorHom.homEquiv ((tensorCotensor.adj K).counit.app Y) ≫
      eComp SSet.{s} X ((cotensor.obj (op K)).obj Y) Y))

namespace SimplicialTensorCotensor

variable (T : SimplicialTensorCotensor (C := C))

instance (X : C) : (T.tensor.obj X).IsLeftAdjoint := (T.tensorHom.adj X).isLeftAdjoint
instance (K : SSet.{s}) : (T.tensor.flip.obj K).IsLeftAdjoint :=
  (T.tensorCotensor.adj K).isLeftAdjoint

/-- The tensor–hom adjunction at the simplicial point. -/
def pointHomEquiv (X Y : C) :
    (((T.tensor.obj X).obj Δ[0]) ⟶ Y) ≃ (X ⟶ Y) :=
  let e := stdSimplex.isTerminalObj₀.uniqueUpToIso
    (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{s}))
  let adjoint : (((T.tensor.obj X).obj Δ[0]) ⟶ Y) ≃ (Δ[0] ⟶ (X ⟶[SSet.{s}] Y)) :=
    T.tensorHom.homEquiv
  adjoint.trans ((Iso.homCongr e (Iso.refl (X ⟶[SSet.{s}] Y))).trans (eHomEquiv SSet.{s}).symm)

private theorem pointHomEquiv_apply (X Y : C) (g : (T.tensor.obj X).obj Δ[0] ⟶ Y) :
    eHomEquiv SSet.{s} (T.pointHomEquiv X Y g) =
      (stdSimplex.isTerminalObj₀.uniqueUpToIso
        (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{s}))).inv ≫
        (T.tensorHom.homEquiv g : Δ[0] ⟶ (X ⟶[SSet.{s}] Y)) := by
  unfold pointHomEquiv
  change eHomEquiv SSet.{s} ((eHomEquiv SSet.{s}).symm _) = _
  rw [Equiv.apply_symm_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
  rfl

private theorem pointHomEquiv_naturality_right {X Y Z : C}
    (g : (T.tensor.obj X).obj Δ[0] ⟶ Y) (f : Y ⟶ Z) :
    T.pointHomEquiv X Z (g ≫ f) = T.pointHomEquiv X Y g ≫ f := by
  apply (eHomEquiv SSet.{s}).injective
  rw [T.pointHomEquiv_apply, eHomEquiv_comp, T.pointHomEquiv_apply,
    T.tensorHom.homEquiv_naturality_three]
  dsimp only [eHomFunctor, eHomWhiskerLeft]
  have he : (λ_ (𝟙_ SSet.{s})).inv = (ρ_ (𝟙_ SSet.{s})).inv :=
    congrArg Iso.inv (Iso.ext unitors_equal)
  simp only [Category.assoc, tensorHom_def, he, rightUnitor_inv_naturality_assoc,
    comp_whiskerRight_assoc]

private theorem pointHomEquiv_naturality_left {X Y Z : C} (f : X ⟶ Y)
    (g : (T.tensor.obj Y).obj Δ[0] ⟶ Z) :
    T.pointHomEquiv X Z ((T.tensor.map f).app Δ[0] ≫ g) = f ≫ T.pointHomEquiv Y Z g := by
  apply (eHomEquiv SSet.{s}).injective
  rw [T.pointHomEquiv_apply, eHomEquiv_comp, T.pointHomEquiv_apply,
    T.tensorHom.homEquiv_naturality_one]
  dsimp only [eHomFunctor, eHomWhiskerRight]
  simp only [Category.assoc, Quiver.Hom.unop_op, tensorHom_def', ← leftUnitor_inv_naturality_assoc]

/-- Tensoring with the simplicial point gives the original object. -/
def tensorPointIso (X : C) : (T.tensor.obj X).obj Δ[0] ≅ X := by
  let h : coyoneda.obj (op ((T.tensor.obj X).obj Δ[0])) ≅ coyoneda.obj (op X) :=
    NatIso.ofComponents (fun Y ↦ (T.pointHomEquiv X Y).toIso) (by
      intro Y Z f
      apply ConcreteCategory.hom_ext
      exact fun g ↦ T.pointHomEquiv_naturality_right g f)
  exact (Coyoneda.fullyFaithful.preimageIso h).symm.unop

@[reassoc]
theorem tensorPointIso_inv_naturality {A B : C} (g : A ⟶ B) :
    (T.tensorPointIso A).inv ≫ (T.tensor.map g).app Δ[0] = g ≫ (T.tensorPointIso B).inv := by
  change T.pointHomEquiv A _ (𝟙 _) ≫ (T.tensor.map g).app Δ[0] = g ≫ T.pointHomEquiv B _ (𝟙 _)
  rw [← T.pointHomEquiv_naturality_right, ← T.pointHomEquiv_naturality_left, Category.id_comp,
    Category.comp_id]

/-- The actual tensor of the unique projection to the simplicial point. -/
abbrev simplexProjection (X : C) (n : ℕ) :
    (T.tensor.obj X).obj Δ[n] ⟶ (T.tensor.obj X).obj Δ[0] :=
  (T.tensor.obj X).map (stdSimplex.isTerminalObj₀.from _)

variable [ModelCategory C]

/-- The pushout-product in the model category, with its specified tensor legs. -/
abbrev pushoutProduct {A B : C} {K L : SSet.{s}} (i : A ⟶ B) (j : K ⟶ L) :=
  (PushoutObjObj.ofHasPushout T.tensor i j).ι

/-- The map from the enriched hom into the pullback of pre- and postcomposition. -/
abbrev mappingComparison {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) :=
  (PullbackObjObj.ofHasPullback (eHomFunctor SSet.{s} C) i p).π

/-- The cotensor map into the pullback of restriction and postcomposition. -/
abbrev cotensorComparison {K L : SSet.{s}} {X Y : C} (j : K ⟶ L) (p : X ⟶ Y) :=
  (PullbackObjObj.ofHasPullback T.cotensor j p).π

/-- The tensor pushout-product and the enriched mapping comparison give the
same lifting problem. -/
theorem hasLiftingProperty_mappingComparison {A B X Y : C} {K L : SSet.{s}}
    (i : A ⟶ B) (j : K ⟶ L) (p : X ⟶ Y) :
    HasLiftingProperty (T.pushoutProduct i j) p ↔
      HasLiftingProperty j (mappingComparison.{s} i p) :=
  T.tensorHom.hasLiftingProperty_iff _ _

/-- The tensor pushout-product and the cotensor comparison give the same
lifting problem. -/
theorem hasLiftingProperty_cotensorComparison {A B X Y : C} {K L : SSet.{s}}
    (i : A ⟶ B) (j : K ⟶ L) (p : X ⟶ Y) :
    HasLiftingProperty (T.pushoutProduct i j) p ↔
      HasLiftingProperty i (T.cotensorComparison j p) :=
  T.tensorCotensor.hasLiftingProperty_iff (PushoutObjObj.ofHasPushout T.tensor i j).flip _

/-- The cofibration part of the simplicial model axiom. -/
def PushoutProductCofibration : Prop :=
  ∀ ⦃A B : C⦄ ⦃K L : SSet.{s}⦄ (i : A ⟶ B) (j : K ⟶ L),
    Cofibration i → Mono j → Cofibration (T.pushoutProduct i j)

/-- Compatibility of the model structure with the chosen tensors and cotensors.
Anodyne extensions are the trivial cofibrations of the Kan model structure. -/
def IsModelCompatible : Prop :=
  T.PushoutProductCofibration ∧
    ∀ ⦃A B : C⦄ ⦃K L : SSet.{s}⦄ (i : A ⟶ B) (j : K ⟶ L),
      Cofibration i → Mono j →
      (WeakEquivalence i ∨ anodyneExtensions j) →
      trivialCofibrations C (T.pushoutProduct i j)

private theorem cofibration_comparison (h : T.PushoutProductCofibration)
    {A B : C} {K L : SSet.{s}} (i : A ⟶ B) (j : K ⟶ L)
    (P : T.tensor.PushoutObjObj i j) [Cofibration i] [Mono j] :
    Cofibration P.ι := by
  let Q := PushoutObjObj.ofHasPushout T.tensor i j
  let e := Q.isPushout.isoIsPushout _ _ P.isPushout
  have w : e.hom ≫ P.ι = Q.ι := by
    apply Q.hom_ext <;> simp [e]
  let e' : Arrow.mk Q.ι ≅ Arrow.mk P.ι :=
    Arrow.isoMk e (Iso.refl _) (by simpa only [Arrow.mk_hom, Iso.refl_hom, Category.comp_id] using w)
  exact (cofibration_iff _).2 (((cofibrations C).arrow_mk_iso_iff e').1
      ((cofibration_iff _).1 (h i j inferInstance inferInstance)))

theorem cofibration_tensorParameter (h : T.PushoutProductCofibration) (X : C) [IsCofibrant X]
    {K L : SSet.{s}} (j : K ⟶ L) [Mono j] : Cofibration ((T.tensor.obj X).map j) :=
  T.cofibration_comparison h (initial.to X) j
    (PushoutObjObj.ofIsInitialLeft T.tensor (initial.to X) j initialIsInitial)

theorem cofibration_tensorObject (h : T.PushoutProductCofibration) (K : SSet.{s})
    {X Y : C} (i : X ⟶ Y) [Cofibration i] : Cofibration ((T.tensor.map i).app K) := by
  let I := (⊥ : (Δ[0] : SSet.{s}).Subcomplex)
  let hI : IsInitial (I : SSet.{s}) := Subcomplex.isInitialBot
  let e := hI.uniqueUpToIso (initialIsInitial (C := SSet.{s}))
  have he : hI.to K = e.hom ≫ initial.to K := hI.hom_ext _ _
  let : Mono (hI.to K) := by rw [he]; infer_instance
  exact T.cofibration_comparison h i (hI.to K)
    (PushoutObjObj.ofIsInitialRight T.tensor i (hI.to K) hI)

theorem weakEquivalence_simplexProjection (h : T.IsModelCompatible)
    (X : C) [IsCofibrant X] (n : ℕ) : WeakEquivalence (T.simplexProjection X n) := by
  let j : (Δ[0] : SSet.{s}) ⟶ Δ[n] := stdSimplex.map (SimplexCategory.const _ _ 0)
  let i := initial.to X
  let P := PushoutObjObj.ofIsInitialLeft T.tensor i j initialIsInitial
  let Q := PushoutObjObj.ofHasPushout T.tensor i j
  let e := Q.isPushout.isoIsPushout _ _ P.isPushout
  have w : e.hom ≫ P.ι = Q.ι := by
    apply Q.hom_ext <;> simp [e]
  have hjsec : j ≫ stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{s}) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  let : Mono j := mono_of_mono_fac hjsec
  have hj : anodyneExtensions j :=
    (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).2
      ⟨inferInstance, simplicialGeometricWeakEquivalences_stdSimplex j⟩
  have hQ := h.2 i j inferInstance inferInstance (Or.inr hj)
  let e' : Arrow.mk Q.ι ≅ Arrow.mk P.ι :=
    Arrow.isoMk e (Iso.refl _) (by simpa only [Arrow.mk_hom, Iso.refl_hom, Category.comp_id] using w)
  have hP := ((trivialCofibrations C).arrow_mk_iso_iff e').1 hQ
  have : WeakEquivalence ((T.tensor.obj X).map j) := (weakEquivalence_iff _).2 hP.2
  exact weakEquivalence_of_precomp_of_fac (fg := 𝟙 _)
    ((T.tensor.obj X).map_comp .. |>.symm.trans
      ((congrArg (T.tensor.obj X).map hjsec).trans ((T.tensor.obj X).map_id _)))

private theorem good_faceSup {n : ℕ}
    (P : (Δ[n] : SSet.{s}).Subcomplex → Prop) (valid : Finset (Fin (n + 1)) → Prop)
    (face : ∀ a, valid a → P (stdSimplex.face a))
    (inter : ∀ a b, valid a → valid b → valid (a ∩ b))
    (glue : ∀ A B, P A → P B → P (A ⊓ B) → P (A ⊔ B))
    (S : Finset (Finset (Fin (n + 1)))) (hS : S.Nonempty) (hv : ∀ a ∈ S, valid a) :
    P (S.sup stdSimplex.face) := by
  classical
  revert hS hv
  refine Nat.strong_induction_on S.card (motive := fun k ↦
    ∀ R : Finset (Finset (Fin (n + 1))), R.card = k →
      R.Nonempty → (∀ a ∈ R, valid a) → P (R.sup stdSimplex.face)) ?_ S rfl
  intro k ih S hk hS hv
  subst k
  obtain ⟨a, ha⟩ := hS
  let R := S.erase a
  have hr : R.card < S.card := Finset.card_erase_lt_of_mem ha
  have hs : insert a R = S := Finset.insert_erase ha
  have hva := hv a ha
  have hvr : ∀ b ∈ R, valid b := fun b hb ↦ hv b (Finset.mem_of_mem_erase hb)
  rw [← hs, Finset.sup_insert]
  by_cases hR : R.Nonempty
  · refine glue _ _ (face a hva) (ih R.card hr R rfl hR hvr) ?_
    let U := R.image (a ∩ ·)
    have he : U.sup stdSimplex.face = stdSimplex.face a ⊓ R.sup stdSimplex.face := by
      rw [show U = _ from rfl, Finset.sup_image]
      calc
        _ = R.sup (fun b ↦ stdSimplex.face a ⊓ stdSimplex.face b) := by
          apply congrArg (Finset.sup R)
          funext b
          exact (stdSimplex.face_inter_face a b).symm
        _ = _ := by
          ext d x
          simp only [Finset.sup_eq_iSup, Subfunctor.min_obj, Subfunctor.iSup_obj,
            Set.mem_iUnion, Set.mem_inter_iff]
          aesop
    rw [← he]
    exact ih U.card (Finset.card_image_le.trans_lt hr) U rfl (hR.image _)
      (by
        intro b hb
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
        exact inter a c hva (hvr c hc))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hR, Finset.sup_empty, sup_bot_eq]
    exact face a hva

private def simplexFaceIso {n : ℕ} {a : Finset (Fin (n + 1))} (ha : a.Nonempty) :
    Δ[a.card - 1] ≅ (stdSimplex.face.{s} a : SSet.{s}) :=
  stdSimplex.isoOfRepresentableBy
    (stdSimplex.faceRepresentableBy a _ (a.orderIsoOfFin (by have := ha.card_pos; omega)))

private theorem weakEquivalence_map_horn (h : T.PushoutProductCofibration)
    (X : C) [IsCofibrant X] (hΔ : ∀ n, WeakEquivalence (T.simplexProjection X n))
    {n : ℕ} (i : Fin (n + 2)) :
    WeakEquivalence ((T.tensor.obj X).map Λ[n + 1, i].ι) := by
  classical
  let F := T.tensor.obj X
  let good := fun A : (Δ[n + 1] : SSet.{s}).Subcomplex ↦
    WeakEquivalence (F.map (stdSimplex.isTerminalObj₀.from A.toSSet))
  let S : Finset (Finset (Fin (n + 2))) := (Finset.univ.erase i).image (fun j ↦ {j}ᶜ)
  have hs : S.Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨{j}ᶜ, Finset.mem_image.mpr ⟨j, by simp [hj], rfl⟩⟩
  have he : S.sup stdSimplex.face = Λ[n + 1, i] := by
    rw [show S = _ from rfl, Finset.sup_image, Finset.sup_eq_iSup, horn_eq_iSup]
    simp [iSup_subtype]
  have hh : good Λ[n + 1, i] := by
    rw [← he]
    refine good_faceSup good (i ∈ ·) ?_ (fun a b ha hb ↦ Finset.mem_inter.mpr ⟨ha, hb⟩) ?_ S hs ?_
    · intro a ha
      let e := simplexFaceIso.{s} ⟨i, ha⟩
      change WeakEquivalence (F.map (stdSimplex.isTerminalObj₀.from _))
      have := hΔ (a.card - 1)
      refine weakEquivalence_of_precomp_of_fac (f := F.map e.hom)
        (fg := T.simplexProjection X (a.card - 1)) ?_
      rw [← F.map_comp, stdSimplex.isTerminalObj₀.hom_ext
        (e.hom ≫ stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _)]
    · intro A B hA hB hAB
      let k : (A ⊓ B : (Δ[n + 1] : SSet.{s}).Subcomplex).toSSet ⟶ A :=
        Subcomplex.homOfLE inf_le_left
      let l : B.toSSet ⟶ (A ⊔ B : (Δ[n + 1] : SSet.{s}).Subcomplex) :=
        Subcomplex.homOfLE le_sup_right
      have : Cofibration (F.map k) := T.cofibration_tensorParameter h X k
      have : WeakEquivalence (F.map k) := by
        let : WeakEquivalence (F.map (stdSimplex.isTerminalObj₀.from A.toSSet)) := hA
        let : WeakEquivalence (F.map (stdSimplex.isTerminalObj₀.from (A ⊓ B).toSSet)) := hAB
        refine weakEquivalence_of_postcomp_of_fac
          (g := F.map (stdSimplex.isTerminalObj₀.from A.toSSet))
          (fg := F.map (stdSimplex.isTerminalObj₀.from (A ⊓ B).toSSet)) ?_
        rw [← F.map_comp, stdSimplex.isTerminalObj₀.hom_ext
          (k ≫ stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _)]
      let sq : Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
      have hl : trivialCofibrations C (F.map l) :=
        (trivialCofibrations C).of_isPushout (sq.isPushout.flip.map F) (mem_trivialCofibrations _)
      have : WeakEquivalence (F.map l) := (weakEquivalence_iff _).2 hl.2
      change WeakEquivalence (F.map (stdSimplex.isTerminalObj₀.from _))
      let : WeakEquivalence (F.map (stdSimplex.isTerminalObj₀.from B.toSSet)) := hB
      have hw : F.map l ≫ F.map (stdSimplex.isTerminalObj₀.from _) =
          F.map (stdSimplex.isTerminalObj₀.from B.toSSet) :=
        (F.map_comp ..).symm.trans (congrArg F.map (stdSimplex.isTerminalObj₀.hom_ext _ _))
      exact weakEquivalence_of_precomp_of_fac hw
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      simpa [eq_comm] using (Finset.mem_erase.mp hj).1
  have : WeakEquivalence (F.map (stdSimplex.isTerminalObj₀.from (Δ[n + 1] : SSet.{s}))) := hΔ _
  let : WeakEquivalence (F.map (stdSimplex.isTerminalObj₀.from (Λ[n + 1, i]).toSSet)) := hh
  refine weakEquivalence_of_postcomp_of_fac
    (g := F.map (stdSimplex.isTerminalObj₀.from (Δ[n + 1] : SSet.{s})))
    (fg := F.map (stdSimplex.isTerminalObj₀.from (Λ[n + 1, i]).toSSet)) ?_
  rw [← F.map_comp, stdSimplex.isTerminalObj₀.hom_ext
    (Λ[n + 1, i].ι ≫ stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _)]

/-- Horns generate all Kan anodyne maps. Under the tensor–hom adjunction
the preimage of the trivial cofibrations is a left lifting class, hence is
closed under pushouts, coproducts, retracts and transfinite composition. -/
theorem trivialCofibration_tensorAnodyne (h : T.PushoutProductCofibration)
    (X : C) [IsCofibrant X] (hΔ : ∀ n, WeakEquivalence (T.simplexProjection X n))
    {K L : SSet.{s}} (j : K ⟶ L) (hj : anodyneExtensions j) :
    trivialCofibrations C ((T.tensor.obj X).map j) := by
  rw [← llp_eq_of_wfs (trivialCofibrations C) (fibrations C)]
  intro A B p hp
  apply (Adjunction.hasLiftingProperty_iff (T.tensorHom.adj X) j p).2
  apply hj
  change SSet.modelCategoryQuillen.J.rlp _
  intro K' L' k hk
  apply (Adjunction.hasLiftingProperty_iff (T.tensorHom.adj X) k p).1
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hk
  have hH : ∀ n (i : Fin (n + 2)), HasLiftingProperty
      ((T.tensor.obj X).map Λ[n + 1, i].ι) p := by
    intro n i
    let : Cofibration ((T.tensor.obj X).map Λ[n + 1, i].ι) :=
      T.cofibration_tensorParameter h X _
    have := T.weakEquivalence_map_horn h X hΔ i
    let : Fibration p := (fibration_iff _).2 hp
    exact ModelCategory.cm4a _ _
  obtain ⟨n, ⟨i⟩⟩ := hk
  exact hH n i

private theorem trivialCofibration_pushoutProduct_left (h : T.PushoutProductCofibration)
    {A B : C} {K L : SSet.{s}} (g : A ⟶ B) (i : K ⟶ L)
    [Cofibration g] [Mono i]
    (hK : trivialCofibrations C ((T.tensor.map g).app K))
    (hL : trivialCofibrations C ((T.tensor.map g).app L)) :
    trivialCofibrations C (T.pushoutProduct g i) := by
  let P := PushoutObjObj.ofHasPushout T.tensor g i
  have hP : trivialCofibrations C P.inr := (trivialCofibrations C).of_isPushout P.isPushout.flip hK
  refine ⟨(cofibration_iff _).1 (h g i inferInstance inferInstance), ?_⟩
  exact (weakEquivalences C).of_precomp P.inr P.ι hP.2 (by rw [P.inr_ι]; exact hL.2)

/-- The comparison of the two tensor pushouts for a trivial cofibration of
objects. Lift first on the base of the attachment, then on its new cell.
The second lift uses the actual tensor pushout-product of the attaching map. -/
private theorem trivialCofibration_attach (h : T.PushoutProductCofibration)
    {A B : C} (g : A ⟶ B) [Cofibration g]
    {K L M N : SSet.{s}} {a : K ⟶ L} {b : K ⟶ M} {c : L ⟶ N} {d : M ⟶ N}
    (sq : IsPushout a b c d) [Mono a]
    (hK : trivialCofibrations C ((T.tensor.map g).app K))
    (hL : trivialCofibrations C ((T.tensor.map g).app L))
    (hM : trivialCofibrations C ((T.tensor.map g).app M)) :
    trivialCofibrations C ((T.tensor.map g).app N) := by
  let U := T.tensor.obj A
  let V := T.tensor.obj B
  let α : U ⟶ V := T.tensor.map g
  let P := PushoutObjObj.ofHasPushout T.tensor g a
  rw [← llp_eq_of_wfs (trivialCofibrations C) (fibrations C)]
  intro E H p hp
  have : HasLiftingProperty (α.app M) p :=
    hasLiftingProperty_of_wfs _ _ hM hp
  have : HasLiftingProperty P.ι p :=
    hasLiftingProperty_of_wfs _ _ (T.trivialCofibration_pushoutProduct_left h g a hK hL) hp
  constructor
  intro x y w
  change CommSq x (α.app N) p y at w
  let base : CommSq (U.map d ≫ x) (α.app M) p (V.map d ≫ y) :=
    ⟨by rw [Category.assoc, w.w, α.naturality_assoc]⟩
  let u := P.isPushout.desc (V.map b ≫ base.lift) (U.map c ≫ x) (by
    change α.app K ≫ V.map b ≫ base.lift = U.map a ≫ U.map c ≫ x
    rw [← α.naturality_assoc, base.fac_left, ← U.map_comp_assoc, ← U.map_comp_assoc, sq.w])
  let cell : CommSq u P.ι p (V.map c ≫ y) :=
    ⟨by
      apply P.hom_ext
      · rw [IsPushout.inl_desc_assoc, Category.assoc, base.fac_right, P.inl_ι_assoc,
          ← V.map_comp_assoc, ← V.map_comp_assoc, sq.w]
      · rw [IsPushout.inr_desc_assoc, Category.assoc, w.w, α.naturality_assoc, P.inr_ι_assoc]⟩
  have hw : V.map a ≫ cell.lift = V.map b ≫ base.lift := by
    rw [← P.inl_ι_assoc, cell.fac_left]
    exact P.isPushout.inl_desc _ _ _
  let z := (sq.map V).desc cell.lift base.lift hw
  refine ⟨⟨⟨z, ?_, ?_⟩⟩⟩
  · apply (sq.map U).hom_ext
    · change U.map c ≫ α.app N ≫ z = U.map c ≫ x
      rw [α.naturality_assoc, IsPushout.inl_desc, ← P.inr_ι_assoc, cell.fac_left]
      exact P.isPushout.inr_desc _ _ _
    · change U.map d ≫ α.app N ≫ z = U.map d ≫ x
      rw [α.naturality_assoc, IsPushout.inr_desc, base.fac_left]
  · apply (sq.map V).hom_ext
    · change V.map c ≫ z ≫ p = V.map c ≫ y
      rw [IsPushout.inl_desc_assoc, cell.fac_right]
    · change V.map d ≫ z ≫ p = V.map d ≫ y
      rw [IsPushout.inr_desc_assoc, base.fac_right]

private theorem trivialCofibration_tensorCoproduct {A B : C} (g : A ⟶ B)
    {J : Type s} (D : J → SSet.{s})
    (hD : ∀ j, trivialCofibrations C ((T.tensor.map g).app (D j))) :
    trivialCofibrations C ((T.tensor.map g).app (∐ D)) := by
  let U := T.tensor.obj A
  let V := T.tensor.obj B
  let α : U ⟶ V := T.tensor.map g
  let F := Discrete.functor D
  let c := colimit.cocone F
  exact (trivialCofibrations C).colimitsOfShape_le _
    (MorphismProperty.colimitsOfShape.mk' (F ⋙ U) (F ⋙ V) (U.mapCocone c) (V.mapCocone c)
      (isColimitOfPreserves U (colimit.isColimit F)) (isColimitOfPreserves V (colimit.isColimit F))
      (whiskerLeft F α) (fun j ↦ hD j.as) _ (fun j ↦ α.naturality _))

private theorem trivialCofibration_tensorIso
    {A B : C} (g : A ⟶ B)
    {K L : SSet.{s}} (e : K ≅ L)
    (hg : trivialCofibrations C ((T.tensor.map g).app K)) :
    trivialCofibrations C ((T.tensor.map g).app L) :=
  ((trivialCofibrations C).arrow_mk_iso_iff
    (Arrow.isoMk ((T.tensor.obj A).mapIso e) ((T.tensor.obj B).mapIso e)
      ((T.tensor.map g).naturality e.hom))).1 hg

private theorem trivialCofibration_tensorSimplex
    (h : T.PushoutProductCofibration) {A B : C} (g : A ⟶ B) [Cofibration g] [WeakEquivalence g]
    (hΔ : ∀ X n, WeakEquivalence (T.simplexProjection X n)) (n : ℕ) :
    trivialCofibrations C ((T.tensor.map g).app Δ[n]) := by
  let α := T.tensor.map g
  have w₀ : WeakEquivalence (α.app (Δ[0] : SSet.{s})) := by
    exact weakEquivalence_of_precomp_of_fac (T.tensorPointIso_inv_naturality g)
  let : WeakEquivalence (T.simplexProjection B n) := hΔ B n
  refine ⟨(cofibration_iff _).1 (T.cofibration_tensorObject h _ g), ?_⟩
  apply (weakEquivalence_iff _).1
  have w := α.naturality (stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{s}))
  exact weakEquivalence_of_postcomp_of_fac w.symm

private abbrev emptySubcomplexInclusion (K : SSet.{s}) : ((⊥ : K.Subcomplex) : SSet.{s}) ⟶ K :=
  (⊥ : K.Subcomplex).ι

open SSet.relativeCellComplexOfMono in
private theorem trivialCofibration_tensorSkeleton
    (h : T.PushoutProductCofibration) {A B : C} (g : A ⟶ B) [Cofibration g] [WeakEquivalence g]
    (hΔ : ∀ X n, WeakEquivalence (T.simplexProjection X n)) (d : ℕ) (K : SSet.{s}) :
    trivialCofibrations C ((T.tensor.map g).app (skeletonOfMono (emptySubcomplexInclusion K) d)) := by
  induction d generalizing K with
  | zero =>
    have he : skeletonOfMono (emptySubcomplexInclusion K) 0 = ⊥ :=
      (skeletonOfMono_zero _).trans (Subfunctor.range_ι _)
    have hA := (Subcomplex.isInitialBot (X := K)).isInitialObj (T.tensor.obj A) _
    have hB := (Subcomplex.isInitialBot (X := K)).isInitialObj (T.tensor.obj B) _
    let : IsIso ((T.tensor.map g).app ((⊥ : K.Subcomplex) : SSet.{s})) :=
      isIso_of_isInitial hA hB _
    exact T.trivialCofibration_tensorIso g (Subcomplex.eqToIso he.symm)
      ((trivialCofibrations C).of_isIso _)
  | succ d ih =>
    let i := emptySubcomplexInclusion K
    let D : SSet.{s} := ∂Δ[d]
    have htop : skeletonOfMono (emptySubcomplexInclusion D) d = ⊤ := by
      apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ d).2
      intro r hr x _
      rw [skeletonOfMono_obj_eq_top _ hr]
      exact Set.mem_univ _
    have hD : trivialCofibrations C ((T.tensor.map g).app D) :=
      T.trivialCofibration_tensorIso g
        (Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso D) (ih D)
    apply T.trivialCofibration_attach h g (isPushout i d).flip
    · exact T.trivialCofibration_tensorCoproduct g (fun _ : Cell i d ↦ D) (fun _ ↦ hD)
    · exact T.trivialCofibration_tensorCoproduct g (fun _ : Cell i d ↦ Δ[d])
        (fun _ ↦ T.trivialCofibration_tensorSimplex h g hΔ d)
    · exact ih K

/-- The successive boundary attachments establish the statement on every
skeleton. The comparison on the whole parameter is their filtered colimit. -/
theorem trivialCofibration_tensorObject
    [(weakEquivalences C).IsStableUnderFilteredColimits.{0, 0}]
    (h : T.PushoutProductCofibration) {A B : C} (g : A ⟶ B) [Cofibration g] [WeakEquivalence g]
    (hΔ : ∀ X n, WeakEquivalence (T.simplexProjection X n)) (K : SSet.{s}) :
    trivialCofibrations C ((T.tensor.map g).app K) := by
  let D := relativeCellComplex K
  let U := T.tensor.obj A
  let V := T.tensor.obj B
  let α : U ⟶ V := T.tensor.map g
  refine ⟨(cofibration_iff _).1 (T.cofibration_tensorObject h K g), ?_⟩
  exact (weakEquivalences C).colimitsOfShape_le _
    (MorphismProperty.colimitsOfShape.mk' (D.F ⋙ U) (D.F ⋙ V)
      (U.mapCocone ⟨K, D.incl⟩) (V.mapCocone ⟨K, D.incl⟩)
      (isColimitOfPreserves U D.isColimit) (isColimitOfPreserves V D.isColimit)
      (whiskerLeft D.F α) (fun d ↦ (T.trivialCofibration_tensorSkeleton h g hΔ d K).2)
      _ (fun d ↦ α.naturality _))

/-- Tensoring with a cofibrant object sends geometric weak equivalences of
simplicial parameters to weak equivalences. As in the printed proof, the map
factors through its graph in the product with a contractible Kan complex
containing its source. -/
theorem weakEquivalence_tensorParameter (h : T.PushoutProductCofibration)
    (X : C) [IsCofibrant X] (hΔ : ∀ n, WeakEquivalence (T.simplexProjection X n))
    {K L : SSet.{s}} (f : K ⟶ L) (hf : simplicialGeometricWeakEquivalences f) :
    WeakEquivalence ((T.tensor.obj X).map f) := by
  let D := factorizationData (monomorphisms SSet.{s}) trivialKanFibrations (terminal.from K)
  let F := T.tensor.obj X
  let i := CartesianMonoidalCategory.lift f D.i
  let p := CartesianMonoidalCategory.fst L D.Z
  let : Mono D.i := D.hi
  have hpb := IsPullback.of_is_product'
    (CartesianMonoidalCategory.tensorProductIsBinaryProduct L D.Z) terminalIsTerminal
  have hp : (monomorphisms SSet.{s}).rlp p := by
    apply (monomorphisms SSet.{s}).rlp.of_isPullback hpb.flip
    change (monomorphisms SSet.{s}).rlp (terminal.from D.Z)
    rw [SSet.rlp_monomorphisms, terminal.hom_ext (terminal.from D.Z) D.p]
    exact D.hp
  let : HasLiftingProperty (initial.to L) p := hp _ inferInstance
  let sq : CommSq (initial.to _) (initial.to L) p (𝟙 L) := ⟨initial.hom_ext _ _⟩
  let t := sq.lift
  have htp : t ≫ p = 𝟙 L := sq.fac_right
  have hip : i ≫ p = f := CartesianMonoidalCategory.lift_fst _ _
  let : Mono i := mono_of_mono_fac (CartesianMonoidalCategory.lift_snd f D.i)
  let : Mono t := mono_of_mono_fac htp
  let W := simplicialGeometricWeakEquivalences.{s}
  let : W.HasTwoOutOfThreeProperty := by
    dsimp [W]
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hp' : W p :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms p hp)
  have hi : W i := W.of_postcomp i p hp' (hip ▸ hf)
  have hid : W (𝟙 L) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 inferInstance
  have ht : W t := W.of_postcomp t p hp' (htp ▸ hid)
  have hi' := T.trivialCofibration_tensorAnodyne h X hΔ i
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences i).2 ⟨inferInstance, hi⟩)
  have ht' := T.trivialCofibration_tensorAnodyne h X hΔ t
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences t).2 ⟨inferInstance, ht⟩)
  let : WeakEquivalence (F.map i) := (weakEquivalence_iff _).2 hi'.2
  let : WeakEquivalence (F.map t) := (weakEquivalence_iff _).2 ht'.2
  let : WeakEquivalence (F.map p) := weakEquivalence_of_precomp_of_fac (fg := 𝟙 _)
    (by rw [← F.map_comp, htp, F.map_id])
  rw [← hip, F.map_comp]
  infer_instance

/-- With all objects cofibrant, Brown factorization extends the skeletal
argument for trivial cofibrations to all weak equivalences of objects. -/
theorem weakEquivalence_tensorObject
    [(weakEquivalences C).IsStableUnderFilteredColimits.{0, 0}]
    (h : T.PushoutProductCofibration) (hΔ : ∀ X n, WeakEquivalence (T.simplexProjection X n))
    {A B : C} [IsCofibrant A] [IsCofibrant B] (g : A ⟶ B) [WeakEquivalence g] (K : SSet.{s}) :
    WeakEquivalence ((T.tensor.map g).app K) := by
  let F := T.tensor.flip.obj K
  let D : CofibrantBrownFactorization g := Classical.choice inferInstance
  let : Cofibration D.i := (cofibration_iff _).2 D.hi
  have hi := T.trivialCofibration_tensorObject h D.i hΔ K
  have hs := T.trivialCofibration_tensorObject h D.s hΔ K
  let : WeakEquivalence (F.map D.i) := (weakEquivalence_iff _).2 hi.2
  let : WeakEquivalence (F.map D.s) := (weakEquivalence_iff _).2 hs.2
  let : WeakEquivalence (F.map D.p) := weakEquivalence_of_precomp_of_fac (fg := 𝟙 _)
    (by rw [← F.map_comp, D.s_p, F.map_id])
  change WeakEquivalence (F.map g)
  rw [← D.fac, F.map_comp]
  infer_instance

/-- The fixed-tensor form of HTT Proposition A.3.1.7. -/
theorem isModelCompatible_iff
    [(weakEquivalences C).IsStableUnderFilteredColimits.{0, 0}]
    (hcof : ∀ X : C, IsCofibrant X) :
    T.IsModelCompatible ↔
      T.PushoutProductCofibration ∧ ∀ X n, WeakEquivalence (T.simplexProjection X n) := by
  constructor
  · intro h
    exact ⟨h.1, fun X n ↦ @weakEquivalence_simplexProjection _ _ _ T _ h X (hcof X) n⟩
  · rintro ⟨h, hΔ⟩
    refine ⟨h, ?_⟩
    intro A B K L i j hi hj ht
    let : Cofibration i := hi
    let : Mono j := hj
    let P := PushoutObjObj.ofHasPushout T.tensor i j
    rcases ht with hi' | hj'
    · let : WeakEquivalence i := hi'
      exact T.trivialCofibration_pushoutProduct_left h i j
        (T.trivialCofibration_tensorObject h i hΔ K) (T.trivialCofibration_tensorObject h i hΔ L)
    · let : IsCofibrant A := hcof A
      let : IsCofibrant B := hcof B
      have ha := T.trivialCofibration_tensorAnodyne h A (hΔ A) j hj'
      have hb := T.trivialCofibration_tensorAnodyne h B (hΔ B) j hj'
      have hP : trivialCofibrations C P.inl :=
        (trivialCofibrations C).of_isPushout P.isPushout ha
      exact ⟨(cofibration_iff _).1 (h i j hi hj),
        (weakEquivalences C).of_precomp P.inl P.ι hP.2 (by rw [P.inl_ι]; exact hb.2)⟩

end SimplicialTensorCotensor

/-- A model structure compatible with a simplicial enrichment admits simplicial
tensors and cotensors satisfying the pushout-product axiom. -/
def IsSimplicialModelCategory (C : Type u) [Category.{v} C]
    [EnrichedOrdinaryCategory SSet.{s} C] [ModelCategory C] : Prop :=
  ∃ T : SimplicialTensorCotensor (C := C), T.IsModelCompatible

/-- **HTT Proposition A.3.1.7.** For a simplicially enriched model category
whose objects are cofibrant and whose weak equivalences are stable under
filtered colimits, simplicial model compatibility is equivalent to having
tensors and cotensors for which the pushout-product of cofibrations is a
cofibration and every standard-simplex tensor projects by a weak equivalence
to the point tensor. -/
theorem isSimplicialModelCategory_iff
    [ModelCategory C] [(weakEquivalences C).IsStableUnderFilteredColimits.{0, 0}]
    (hcof : ∀ X : C, IsCofibrant X) :
    IsSimplicialModelCategory.{s} C ↔
      ∃ T : SimplicialTensorCotensor (C := C), T.PushoutProductCofibration ∧
        ∀ X n, WeakEquivalence (T.simplexProjection X n) :=
  exists_congr fun T ↦ T.isModelCompatible_iff hcof


end

end HigherToposTheory
