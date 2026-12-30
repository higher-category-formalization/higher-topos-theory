module

public import HigherToposTheory.Chapter5.PresentableCategoriesDuality
public import HigherToposTheory.Chapter5.PrRKappaLimits
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter3.CartesianCategoricalFibrationsArbitraryBase
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter5.AdjointKappaContinuity
import HigherToposTheory.Chapter5.AssociatedFunctorClassification
import HigherToposTheory.Chapter5.HomotopyReflection
import HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter5.UniverseLiftAdjunction
import HigherToposTheory.Chapter6.ColimitCompletion.EssentialImage
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CocartesianBaseChange

/-!
# Duality of compactly generated ∞-categories (HTT Notation 5.5.7.7)

Formalization of [HTT Notation 5.5.7.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=521)
(April 9, 2017, printed p. 503, PDF p. 521):

1. **Subcategories, simplicial nerves, quasicategory structure, and the `Rex(κ)` intersection**:
   - `prLKappa` / `largePrLKappa` (`κ`-compactly generated `∞`-categories and functors preserving
     small colimits and `κ`-compact objects) and `prRKappa` / `largePrRKappa` (`κ`-compactly
     generated `∞`-categories and `κ`-continuous functors preserving small limits), together with
     `prRKappaSimplicial`, `prRKappaNerveIso`, quasicategory theorems (`quasicategory_prLKappa`,
     `quasicategory_largePrLKappa`, `quasicategory_prRKappa`, `quasicategory_largePrRKappa`,
     `quasicategory_catRexKappa`, `quasicategory_largeCatRexKappa`), and subcategory inclusions
     `prLKappa_le_prLAt`, `largePrLKappa_le_prL`, and `largePrRKappa_le_prR`.
   - `largeCatRexKappa` (`\widehat{Cat}_∞^{Rex(κ)} ⊆ \widehat{Cat}_∞`), `essSmallCatSubcomplex`
     (the replete subcategory `Cat_∞ ⊆ \widehat{Cat}_∞` of essentially `u`-small `∞`-categories),
     and `essSmallCatRexKappa`, satisfying the literal subcomplex intersection
     `essSmallCatRexKappa κ = largeCatRexKappa κ ⊓ essSmallCatSubcomplex` and receiving a
     categorical equivalence `uliftCatRexKappaEquivalence κ` from the universe lift of
     `catRexKappa.{u, u} κ`.
2. **Adjoint correspondence via HTT Proposition 5.5.7.2 and Corollary 5.5.2.9**:
   - `IsQuasicategoryLeftAdjoint.mem_prLKappa_iff_mem_prRKappa`: for an adjunction `F ⊣ G`, `F`
     defines an edge of `prLKappa κ` if and only if `G` defines an edge of `prRKappa κ`.
   - `mem_largePrLKappa_iff_exists_rightAdjoint_mem_largePrRKappa` and
     `mem_largePrRKappa_iff_exists_leftAdjoint_mem_largePrLKappa`.
3. **Restriction of `Pr^L ≃ (Pr^R)^op` to `Pr^L_κ ≃ (Pr^R_κ)^op`**:
   - Reusing the canonical duality `prLToPrROp : (prL.{u} : SSet.{u + 2}) ⟶ (prR.{u} : SSet.{u + 2}).op`
     and `prROpToPrL : (prR.{u} : SSet.{u + 2}).op ⟶ (prL.{u} : SSet.{u + 2})` of HTT Corollary 5.5.3.4
     (`HigherToposTheory.Chapter5.PresentableCategoriesDuality`), we prove that `prLToPrROp` and
     `prROpToPrL` act on morphisms by passing to adjoints and restrict strictly along the
     subcategory inclusions `largePrLKappa_le_prL κ` and `largePrRKappa_le_prR κ` to inverse
     categorical equivalences
     `largePrLKappaDuality κ : (largePrLKappa.{u} κ : SSet.{u + 2}) ⟶ (largePrRKappa.{u} κ : SSet.{u + 2}).op`
     and
     `largePrRKappaDuality κ : (largePrRKappa.{u} κ : SSet.{u + 2}).op ⟶ (largePrLKappa.{u} κ : SSet.{u + 2})`
     (alongside the universe-polymorphic equivalences `prLKappaDuality.{u, w} κ` and
     `prRKappaDuality.{u, w} κ`).
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.PresentableFibrations
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Quasicategory and homotopy-reflection theorems for `catInfinitySubcategory` -/

private theorem quasicategory_of_iso_local {X Y : SSet.{w}} [X.Quasicategory] (e : X ≅ Y) :
    Y.Quasicategory := by
  let : InnerFibration e.inv := (innerFibration_iff _).2 (innerFibrations.of_isIso e.inv)
  exact quasicategory_of_innerFibration e.inv

private theorem kanComplex_of_iso_local {X Y : SSet.{w}} [X.KanComplex] (e : X ≅ Y) :
    Y.KanComplex :=
  (kanComplex_iff_hornFilling Y).2 fun n i f ↦ by
    obtain ⟨σ, hσ⟩ := (kanComplex_iff_hornFilling X).1 inferInstance n i (f ≫ e.inv)
    exact ⟨σ ≫ e.hom, by rw [← Category.assoc, hσ, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

private theorem subcomplex_range_le_of_yonedaEquiv_mem {X : SSet.{w}} {A : X.Subcomplex}
    {n : ℕ} {e : (Δ[n] : SSet.{w}) ⟶ X} (he : SSet.yonedaEquiv e ∈ A.obj (op ⦋n⦌)) :
    Subcomplex.range e ≤ A := by
  rintro ⟨m⟩ _ ⟨z, rfl⟩
  have hz : e.app (op m) z = X.map (stdSimplex.objEquiv z).op (SSet.yonedaEquiv e) := by
    rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map,
      Equiv.symm_apply_apply]
  rw [hz]
  exact A.map _ he

private theorem areHomotopic_of_homObject_edge {C D : SmallQuasicategory.{w}}
    (e : (C ⟶[SSet.{w + 1}] D) _⦋1⦌) :
    AreHomotopic
      (catInfinity.homVertexEquiv C D ((C ⟶[SSet.{w + 1}] D).δ (1 : Fin 2) e))
      (catInfinity.homVertexEquiv C D ((C ⟶[SSet.{w + 1}] D).δ (0 : Fin 2) e)) := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : (catInfinity.lift C).Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let : (catInfinity.funSpace C D).Quasicategory := quasicategory_ihom _ _
  let v₀ := (C ⟶[SSet.{w + 1}] D).δ (1 : Fin 2) e
  let v₁ := (C ⟶[SSet.{w + 1}] D).δ (0 : Fin 2) e
  let f₀ := catInfinity.homVertexEquiv C D v₀
  let f₁ := catInfinity.homVertexEquiv C D v₁
  let eInc : (catInfinity.funSpace C D).Edge
      ((catInfinity.homInclusion C D).app (op ⦋0⦌) v₀)
      ((catInfinity.homInclusion C D).app (op ⦋0⦌) v₁) :=
    (Edge.mk' e).map (catInfinity.homInclusion C D)
  have hMem : eInc.edge ∈ (Subcomplex.range (catInfinity.homInclusion C D)).obj (op ⦋1⦌) :=
    ⟨e, rfl⟩
  have hIso : IsIso (HomotopyCategory.homMk eInc) :=
    (catInfinity.edge_mem_range_homInclusion_iff C D eInc).1 hMem
  have hV₀ : (catInfinity.homInclusion C D).app (op ⦋0⦌) v₀ =
      (functorSimplicialSetVertexEquiv (catInfinity.lift C) (catInfinity.lift D)).symm
        ((SSet.uliftFunctor.{w + 1, w}).map f₀) :=
    catInfinity.homInclusion_app_vertex v₀
  have hV₁ : (catInfinity.homInclusion C D).app (op ⦋0⦌) v₁ =
      (functorSimplicialSetVertexEquiv (catInfinity.lift C) (catInfinity.lift D)).symm
        ((SSet.uliftFunctor.{w + 1, w}).map f₁) :=
    catInfinity.homInclusion_app_vertex v₁
  have hLift : AreHomotopic ((SSet.uliftFunctor.{w + 1, w}).map f₀)
      ((SSet.uliftFunctor.{w + 1, w}).map f₁) := by
    refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (Quot.sound ⟨?_⟩)
    exact eqToIso (congrArg HomotopyCategory.mk hV₀.symm) ≪≫
      @asIso _ _ _ _ (HomotopyCategory.homMk eInc) hIso ≪≫
      eqToIso (congrArg HomotopyCategory.mk hV₁)
  exact areHomotopic_of_uliftFunctor_map hLift

private theorem kanComplex_vertexSpannedSubcomplex_of_edge_iff {H : SSet.{w}} [H.KanComplex]
    {R : H _⦋0⦌ → Prop}
    (hEdge : ∀ e : H _⦋1⦌, R (H.δ (1 : Fin 2) e) ↔ R (H.δ (0 : Fin 2) e)) :
    (vertexSpannedSubcomplex R : SSet.{w}).KanComplex := by
  let A := vertexSpannedSubcomplex R
  refine (kanComplex_iff_hornFilling (A : SSet.{w})).2 fun n i f ↦ ?_
  obtain ⟨σ, hσ⟩ := (kanComplex_iff_hornFilling H).1 inferInstance n i (f ≫ A.ι)
  have hFaceMem (j : Fin (n + 2)) (hj : j ≠ i) (k' : Fin (n + 1)) :
      R (σ.app (op ⦋0⦌)
        ((stdSimplex.δ j).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k'))) := by
    have hEq : (stdSimplex.δ j ≫ σ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k') =
        (horn.ι i j hj ≫ f ≫ A.ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k') := by
      rw [← horn.ι_ι i j hj, Category.assoc, hσ]
    change R ((stdSimplex.δ j ≫ σ).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k'))
    rw [hEq]
    exact (mem_vertexSpannedSubcomplex_zero_iff R _).1
      ((horn.ι i j hj ≫ f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k')).property
  have hSuccAbove {m : ℕ} (j : Fin (m + 2)) (k' : Fin (m + 1)) :
      (stdSimplex.δ j : (Δ[m] : SSet.{w}) ⟶ Δ[m + 1]).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm k') =
        stdSimplex.obj₀Equiv.symm (j.succAbove k') := by
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  have hRange : Subcomplex.range σ ≤ A := by
    rw [range_le_vertexSpannedSubcomplex_iff]
    intro t
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    cases n with
    | zero =>
      let s : H _⦋1⦌ := SSet.yonedaEquiv σ
      have h0 : σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = H.δ (1 : Fin 2) s := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const]
      have h1 : σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = H.δ (0 : Fin 2) s := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
          SSet.yonedaEquiv_const]
      fin_cases i
      · have hR0 : R (H.δ (1 : Fin 2) s) := by
          have hm := hFaceMem 1 (by decide) 0
          rwa [hSuccAbove 1 0, show (1 : Fin 2).succAbove 0 = 0 from rfl, h0] at hm
        fin_cases k
        · change R (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)); rwa [h0]
        · change R (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)); rw [h1]; exact (hEdge s).1 hR0
      · have hR1 : R (H.δ (0 : Fin 2) s) := by
          have hm := hFaceMem 0 (by decide) 0
          rwa [hSuccAbove 0 0, show (0 : Fin 2).succAbove 0 = 1 from rfl, h1] at hm
        fin_cases k
        · change R (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)); rw [h0]; exact (hEdge s).2 hR1
        · change R (σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)); rwa [h1]
    | succ m =>
      have hex : ∃ j : Fin (m + 3), j ≠ i ∧ j ≠ k := by
        by_cases h0 : (0 : Fin (m + 3)) ≠ i ∧ (0 : Fin (m + 3)) ≠ k
        · exact ⟨0, h0⟩
        · by_cases h1 : (1 : Fin (m + 3)) ≠ i ∧ (1 : Fin (m + 3)) ≠ k
          · exact ⟨1, h1⟩
          · simp only [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_one] at h0 h1
            refine ⟨⟨2, by omega⟩, ?_, ?_⟩ <;> simp only [ne_eq, Fin.ext_iff] <;> omega
      obtain ⟨j, hji, hjk⟩ := hex
      obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hjk.symm
      have hm := hFaceMem j hji k'
      rwa [hSuccAbove j k', hk'] at hm
  refine ⟨Subcomplex.lift σ hRange, ?_⟩
  apply (cancel_mono A.ι).1
  rw [Category.assoc, Subcomplex.lift_ι, hσ]

/-- Whenever `R` is closed under identities, composition, and homotopy on objects satisfying `P`,
`catInfinitySubcategory P R` is a quasicategory (by HTT Proposition 1.1.5.10 via its simplicial
subcategory nerve isomorphism). -/
theorem quasicategory_catInfinitySubcategory {P : SmallQuasicategory.{w} → Prop}
    {R : ∀ C D : SmallQuasicategory.{w}, (C.1 ⟶ D.1) → Prop}
    (hid : ∀ C, P C → R C C (𝟙 C.1))
    (hcomp : ∀ {C D E : SmallQuasicategory.{w}}, P C → P D → P E →
      ∀ (f : C.1 ⟶ D.1) (g : D.1 ⟶ E.1), R C D f → R D E g → R C E (f ≫ g))
    (hhom : ∀ {C D : SmallQuasicategory.{w}}, P C → P D →
      ∀ {f g : C.1 ⟶ D.1}, AreHomotopic f g → R C D f → R C D g) :
    (catInfinitySubcategory P R : SSet.{w + 1}).Quasicategory := by
  let hData := catInfinity.isSimplicialSubcategoryData hid hcomp
  have hKan : ∀ x y : hData.simplicialSubcategory, (x ⟶[SSet.{w + 1}] y).KanComplex := by
    intro x y
    let : (x.1 ⟶[SSet.{w + 1}] y.1).KanComplex := catInfinity.kanComplex_hom x.1 y.1
    let : y.1.1.Quasicategory := y.1.2
    refine kanComplex_vertexSpannedSubcomplex_of_edge_iff fun e ↦ ?_
    have h := areHomotopic_of_homObject_edge e
    exact ⟨hhom x.2 y.2 h, hhom x.2 y.2 h.symm⟩
  let : (simplicialNerveFunctor.obj hData.simplicialSubcategory).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{w + 1} hData.simplicialSubcategory) _ _
      hKan
  exact quasicategory_of_iso_local hData.simplicialSubcategoryNerveIso

private theorem areHomotopic_coherentIso_local {K : SSet.{w}} (f g : K ⟶ coherentIso.{w}) :
    AreHomotopic f g := by
  have := coherentIso_kanComplex.{w}
  obtain ⟨z, H, h₀, h₁⟩ := exists_coherentIsoHomotopy_const_of_isWeaklyContractible
    coherentIso_isWeaklyContractible (𝟙 coherentIso.{w})
  have h : AreHomotopic (SSet.const z) (𝟙 coherentIso.{w}) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_eq_of_coherentCylinder H h₀ h₁)
  have key (k : K ⟶ coherentIso.{w}) : AreHomotopic (SSet.const z) k := by
    simpa only [SSet.comp_const, Category.comp_id] using h.comp_left k
  exact (key f).symm.trans (key g)

private theorem areHomotopic_comp_coherentCylinder_local {K T C : SSet.{w}} [C.Quasicategory]
    (H : T ⊗ coherentIso.{w} ⟶ C) (a : K ⟶ T) (f g : K ⟶ coherentIso.{w}) :
    AreHomotopic (lift a f ≫ H) (lift a g ≫ H) := by
  have := coherentIso_kanComplex.{w}
  obtain ⟨G, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_coherentIso_local f g))
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder (lift (fst _ _ ≫ a) G ≫ H) ?_ ?_)
  · rw [← Category.assoc, comp_lift, lift_fst_assoc, Category.id_comp, h₀]
  · rw [← Category.assoc, comp_lift, lift_fst_assoc, Category.id_comp, h₁]

private theorem range_le_catInfinitySubcategory_of_areHomotopic
    {P : SmallQuasicategory.{w} → Prop}
    {R : ∀ C D : SmallQuasicategory.{w}, (C.1 ⟶ D.1) → Prop}
    (hid : ∀ C, P C → R C C (𝟙 C.1))
    (hP : ∀ {C C' : SmallQuasicategory.{w}} {a : C.1 ⟶ C'.1},
      SSet.categoricalEquivalences a → P C' → P C)
    (hR : ∀ {C D C' D' : SmallQuasicategory.{w}}, P C' → P D' →
      ∀ {F : C.1 ⟶ D.1} {F' : C'.1 ⟶ D'.1}, AreEquivalentFunctors F F' → R C' D' F' → R C D F)
    {T : SSet.{w + 1}} {f g : T ⟶ catInfinity.{w}} (hfg : AreHomotopic f g)
    (hg : Subcomplex.range g ≤ catInfinitySubcategory P R) :
    Subcomplex.range f ≤ catInfinitySubcategory P R := by
  apply catInfinitySubcategory_isEdgeDetermined P R
  intro e
  obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{w}) (F : C.1 ⟶ D.1),
    e ≫ f = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  obtain ⟨C', D', F', hF'⟩ : ∃ (C' D' : SmallQuasicategory.{w}) (F' : C'.1 ⟶ D'.1),
    e ≫ g = catInfinityEdgeOf F' := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  have hEqF : AreEquivalentFunctors F F' :=
    .of_catInfinityEdgeOf_areHomotopic (by rw [← hF, ← hF']; exact hfg.comp_left e)
  have hMem' : SSet.yonedaEquiv (catInfinityEdgeOf F') ∈
      (catInfinitySubcategory P R).obj (op ⦋1⦌) := by
    rw [← hF']
    exact hg (op ⦋1⦌) ⟨SSet.yonedaEquiv e, (SSet.yonedaEquiv_comp e g).symm⟩
  have hTriple := (mem_catInfinitySubcategory_one_iff hid
    ((catInfinity.edgeEquiv C' D').symm F')).1 hMem'
  rw [Equiv.apply_symm_apply] at hTriple
  obtain ⟨a, b, ha, hb, -⟩ := id hEqF
  have hMem : SSet.yonedaEquiv (catInfinityEdgeOf F) ∈
      (catInfinitySubcategory P R).obj (op ⦋1⦌) := by
    refine (mem_catInfinitySubcategory_one_iff hid ((catInfinity.edgeEquiv C D).symm F)).2 ?_
    rw [Equiv.apply_symm_apply]
    exact ⟨hP ha hTriple.1, hP hb hTriple.2.1, hR hTriple.1 hTriple.2.1 hEqF hTriple.2.2⟩
  rw [← hF] at hMem
  exact subcomplex_range_le_of_yonedaEquiv_mem hMem

private theorem areHomotopic_of_comp_catInfinitySubcategory_ι
    {P : SmallQuasicategory.{w} → Prop}
    {R : ∀ C D : SmallQuasicategory.{w}, (C.1 ⟶ D.1) → Prop}
    (hid : ∀ C, P C → R C C (𝟙 C.1))
    (hcomp : ∀ {C D E : SmallQuasicategory.{w}}, P C → P D → P E →
      ∀ (f : C.1 ⟶ D.1) (g : D.1 ⟶ E.1), R C D f → R D E g → R C E (f ≫ g))
    (hP : ∀ {C C' : SmallQuasicategory.{w}} {a : C.1 ⟶ C'.1},
      SSet.categoricalEquivalences a → P C' → P C)
    (hR : ∀ {C D C' D' : SmallQuasicategory.{w}}, P C' → P D' →
      ∀ {F : C.1 ⟶ D.1} {F' : C'.1 ⟶ D'.1}, AreEquivalentFunctors F F' → R C' D' F' → R C D F)
    {T : SSet.{w + 1}} {f g : T ⟶ (catInfinitySubcategory P R : SSet.{w + 1})}
    (h : AreHomotopic (f ≫ (catInfinitySubcategory P R).ι)
      (g ≫ (catInfinitySubcategory P R).ι)) :
    AreHomotopic f g := by
  let A := catInfinitySubcategory P R
  let : (A : SSet.{w + 1}).Quasicategory := quasicategory_catInfinitySubcategory hid hcomp
    (fun {C D} hC hD {_ _} hfg hf ↦ by
      let : C.1.Quasicategory := C.2
      let : D.1.Quasicategory := D.2
      exact hR hC hD (.of_areHomotopic hfg.symm) hf)
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  have hHomH : AreHomotopic H (fst T coherentIso.{w + 1} ≫ f ≫ A.ι) := by
    have hId : lift (fst T coherentIso.{w + 1}) (snd T coherentIso.{w + 1}) = 𝟙 _ :=
      lift_fst_snd
    have hCyl := areHomotopic_comp_coherentCylinder_local H (fst T coherentIso.{w + 1})
      (snd T coherentIso.{w + 1}) (SSet.const coherentIso.x₀)
    rw [hId, Category.id_comp] at hCyl
    have hR0 : lift (fst T coherentIso.{w + 1}) (SSet.const coherentIso.x₀) ≫ H =
        fst T coherentIso.{w + 1} ≫ f ≫ A.ι := by
      have hLift : lift (fst T coherentIso.{w + 1}) (SSet.const coherentIso.x₀) =
          fst T coherentIso.{w + 1} ≫ lift (𝟙 T) (SSet.const coherentIso.x₀) := by
        rw [comp_lift, Category.comp_id, SSet.comp_const]
      rw [hLift, Category.assoc, h₀]
    rwa [hR0] at hCyl
  have hRangeG : Subcomplex.range (fst T coherentIso.{w + 1} ≫ f ≫ A.ι) ≤ A := by
    rintro n _ ⟨x, rfl⟩
    exact ((fst T coherentIso.{w + 1} ≫ f).app n x).property
  have hRangeH : Subcomplex.range H ≤ A :=
    range_le_catInfinitySubcategory_of_areHomotopic hid hP hR hHomH hRangeG
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder (Subcomplex.lift H hRangeH) ?_ ?_)
  · apply (cancel_mono A.ι).1; rw [Category.assoc, Subcomplex.lift_ι, h₀]
  · apply (cancel_mono A.ι).1; rw [Category.assoc, Subcomplex.lift_ι, h₁]

private theorem isIso_homMk_catInfinitySubcategory_of_categoricalEquivalences
    {P : SmallQuasicategory.{w} → Prop}
    {R : ∀ C D : SmallQuasicategory.{w}, (C.1 ⟶ D.1) → Prop}
    (hid : ∀ C, P C → R C C (𝟙 C.1))
    (hcomp : ∀ {C D E : SmallQuasicategory.{w}}, P C → P D → P E →
      ∀ (f : C.1 ⟶ D.1) (g : D.1 ⟶ E.1), R C D f → R D E g → R C E (f ≫ g))
    (hhom : ∀ {C D : SmallQuasicategory.{w}}, P C → P D →
      ∀ {f g : C.1 ⟶ D.1}, AreHomotopic f g → R C D f → R C D g)
    (heq : ∀ {C D : SmallQuasicategory.{w}}, P C → P D →
      ∀ {f : C.1 ⟶ D.1}, SSet.categoricalEquivalences f → R C D f)
    {C D : SmallQuasicategory.{w}} (hC : P C) (hD : P D)
    {f : C.1 ⟶ D.1} (hf : SSet.categoricalEquivalences f) :
    ∃ (x y : (catInfinitySubcategory P R : SSet.{w + 1}) _⦋0⦌) (e : Edge x y),
      x.val = catInfinity.vertexEquiv.symm C ∧
      y.val = catInfinity.vertexEquiv.symm D ∧
      IsIso (HomotopyCategory.homMk e) := by
  let A := catInfinitySubcategory P R
  let : (A : SSet.{w + 1}).Quasicategory := quasicategory_catInfinitySubcategory hid hcomp hhom
  have hxMem : catInfinity.vertexEquiv.symm C ∈ A.obj (op ⦋0⦌) := by
    rw [mem_catInfinitySubcategory_zero_iff hid, Equiv.apply_symm_apply]; exact hC
  have hyMem : catInfinity.vertexEquiv.symm D ∈ A.obj (op ⦋0⦌) := by
    rw [mem_catInfinitySubcategory_zero_iff hid, Equiv.apply_symm_apply]; exact hD
  let x : (A : SSet.{w + 1}) _⦋0⦌ := ⟨catInfinity.vertexEquiv.symm C, hxMem⟩
  let y : (A : SSet.{w + 1}) _⦋0⦌ := ⟨catInfinity.vertexEquiv.symm D, hyMem⟩
  let eCat := catInfinityEdgeOf f
  have heMem : SSet.yonedaEquiv eCat ∈ A.obj (op ⦋1⦌) := by
    refine (mem_catInfinitySubcategory_one_iff hid ((catInfinity.edgeEquiv C D).symm f)).2 ?_
    rw [Equiv.apply_symm_apply]
    exact ⟨hC, hD, heq hC hD hf⟩
  have heSrc : catInfinity.{w}.δ (1 : Fin 2) (SSet.yonedaEquiv eCat) = x.val := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact ((catInfinity.edgeEquiv C D).symm f).property.1
  have heTgt : catInfinity.{w}.δ (0 : Fin 2) (SSet.yonedaEquiv eCat) = y.val := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact ((catInfinity.edgeEquiv C D).symm f).property.2
  let eAmb : catInfinity.{w}.Edge x.val y.val := Edge.mk (SSet.yonedaEquiv eCat) heSrc heTgt
  have heAmbIso : IsIso (HomotopyCategory.homMk eAmb) := by
    have h1 := (isIso_homMk_catInfinity_iff_categoricalEquivalences f).2 hf
    exact isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv eCat)) eAmb rfl h1
  obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct eAmb).1 heAmbIso
  have hInvSrc : catInfinity.vertexEquiv
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm I.inv.edge)) = D := by
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, I.inv.src_eq]
    exact Equiv.apply_symm_apply _ D
  have hInvTgt : catInfinity.vertexEquiv
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm I.inv.edge)) = C := by
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, I.inv.tgt_eq]
    exact Equiv.apply_symm_apply _ C
  obtain ⟨g, hg⟩ := exists_eq_catInfinityEdgeOf (SSet.yonedaEquiv.symm I.inv.edge) hInvSrc hInvTgt
  have hInvEdgeIso : IsIso (HomotopyCategory.homMk I.inv) :=
    (isIso_homMk_iff_nonempty_invStruct I.inv).2 ⟨⟨eAmb, I.invHomId, I.homInvId⟩⟩
  have hEqI : I.inv.edge = SSet.yonedaEquiv (catInfinityEdgeOf g) := by
    have h1 := congrArg SSet.yonedaEquiv hg
    rwa [Equiv.apply_symm_apply] at h1
  have hgCat : SSet.categoricalEquivalences g :=
    (isIso_homMk_catInfinity_iff_categoricalEquivalences g).1
      (isIso_homMk_of_edge_eq I.inv (Edge.mk' (SSet.yonedaEquiv (catInfinityEdgeOf g)))
        hEqI hInvEdgeIso)
  have hInvMem : I.inv.edge ∈ A.obj (op ⦋1⦌) := by
    rw [hEqI]
    refine (mem_catInfinitySubcategory_one_iff hid ((catInfinity.edgeEquiv D C).symm g)).2 ?_
    rw [Equiv.apply_symm_apply]
    exact ⟨hD, hC, heq hD hC hgCat⟩
  have hIdMem {Z : SmallQuasicategory.{w}} (hZ : P Z) :
      (Edge.id (catInfinity.vertexEquiv.symm Z)).edge ∈ A.obj (op ⦋1⦌) :=
    A.map (SimplexCategory.σ 0).op
      ((mem_catInfinitySubcategory_zero_iff hid _).2 (by rw [Equiv.apply_symm_apply]; exact hZ))
  have hTwoMem (σ : catInfinity.{w} _⦋2⦌)
      (hd2 : catInfinity.{w}.δ (2 : Fin 3) σ ∈ A.obj (op ⦋1⦌))
      (hd0 : catInfinity.{w}.δ (0 : Fin 3) σ ∈ A.obj (op ⦋1⦌))
      (hd1 : catInfinity.{w}.δ (1 : Fin 3) σ ∈ A.obj (op ⦋1⦌)) :
      σ ∈ A.obj (op ⦋2⦌) := by
    have hRange : Subcomplex.range (SSet.yonedaEquiv.symm σ) ≤ A := by
      apply catInfinitySubcategory_isEdgeDetermined P R
      intro k
      let θ : ⦋1⦌ ⟶ ⦋2⦌ := stdSimplex.objEquiv (SSet.yonedaEquiv k)
      have hk : k = stdSimplex.map θ := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_map, Equiv.symm_apply_apply]
      rw [hk, SSet.yonedaEquiv_symm_naturality_left θ σ]
      apply subcomplex_range_le_of_yonedaEquiv_mem
      rw [Equiv.apply_symm_apply]
      have hmono₀ : θ.toOrderHom 0 ≤ θ.toOrderHom 1 :=
        θ.toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
      generalize ha0 : θ.toOrderHom 0 = a0 at hmono₀
      generalize ha1 : θ.toOrderHom 1 = a1 at hmono₀
      fin_cases a0 <;> fin_cases a1
      · have hEq : θ = SimplexCategory.σ 0 ≫
            SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
          ext i; fin_cases i
          · change Fin.val (θ.toOrderHom 0) = _; rw [ha0]; rfl
          · change Fin.val (θ.toOrderHom 1) = _; rw [ha1]; rfl
        rw [hEq, op_comp, op_comp, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp]
        exact A.map (SimplexCategory.σ 0).op (A.map (SimplexCategory.δ (1 : Fin 2)).op hd2)
      · have hEq : θ = SimplexCategory.δ (2 : Fin 3) := by
          ext i; fin_cases i
          · change Fin.val (θ.toOrderHom 0) = _; rw [ha0]; rfl
          · change Fin.val (θ.toOrderHom 1) = _; rw [ha1]; rfl
        rw [hEq]; exact hd2
      · have hEq : θ = SimplexCategory.δ (1 : Fin 3) := by
          ext i; fin_cases i
          · change Fin.val (θ.toOrderHom 0) = _; rw [ha0]; rfl
          · change Fin.val (θ.toOrderHom 1) = _; rw [ha1]; rfl
        rw [hEq]; exact hd1
      · exact absurd hmono₀ (by decide)
      · have hEq : θ = SimplexCategory.σ 0 ≫
            SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
          ext i; fin_cases i
          · change Fin.val (θ.toOrderHom 0) = _; rw [ha0]; rfl
          · change Fin.val (θ.toOrderHom 1) = _; rw [ha1]; rfl
        rw [hEq, op_comp, op_comp, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp]
        exact A.map (SimplexCategory.σ 0).op (A.map (SimplexCategory.δ (0 : Fin 2)).op hd2)
      · have hEq : θ = SimplexCategory.δ (0 : Fin 3) := by
          ext i; fin_cases i
          · change Fin.val (θ.toOrderHom 0) = _; rw [ha0]; rfl
          · change Fin.val (θ.toOrderHom 1) = _; rw [ha1]; rfl
        rw [hEq]; exact hd0
      · exact absurd hmono₀ (by decide)
      · exact absurd hmono₀ (by decide)
      · have hEq : θ = SimplexCategory.σ 0 ≫
            SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
          ext i; fin_cases i
          · change Fin.val (θ.toOrderHom 0) = _; rw [ha0]; rfl
          · change Fin.val (θ.toOrderHom 1) = _; rw [ha1]; rfl
        rw [hEq, op_comp, op_comp, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp]
        exact A.map (SimplexCategory.σ 0).op (A.map (SimplexCategory.δ (0 : Fin 2)).op hd0)
    have hApp := hRange (op ⦋2⦌) ⟨stdSimplex.objEquiv.symm (𝟙 ⦋2⦌), rfl⟩
    have hY : (SSet.yonedaEquiv.symm σ).app (op ⦋2⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) = σ :=
      Equiv.apply_symm_apply SSet.yonedaEquiv σ
    rwa [hY] at hApp
  let eSub : (A : SSet.{w + 1}).Edge x y :=
    Edge.mk ⟨SSet.yonedaEquiv eCat, heMem⟩ (Subtype.ext heSrc) (Subtype.ext heTgt)
  let invSub : (A : SSet.{w + 1}).Edge y x :=
    Edge.mk ⟨I.inv.edge, hInvMem⟩ (Subtype.ext I.inv.src_eq) (Subtype.ext I.inv.tgt_eq)
  have hS1 := hTwoMem I.homInvId.simplex
    (by rw [I.homInvId.d₂]; exact heMem)
    (by rw [I.homInvId.d₀]; exact hInvMem)
    (by rw [I.homInvId.d₁]; exact hIdMem hC)
  have hS2 := hTwoMem I.invHomId.simplex
    (by rw [I.invHomId.d₂]; exact hInvMem)
    (by rw [I.invHomId.d₀]; exact heMem)
    (by rw [I.invHomId.d₁]; exact hIdMem hD)
  refine ⟨x, y, eSub, rfl, rfl, (isIso_homMk_iff_nonempty_invStruct eSub).2 ⟨⟨invSub,
    Edge.CompStruct.mk ⟨I.homInvId.simplex, hS1⟩ (Subtype.ext I.homInvId.d₂)
      (Subtype.ext I.homInvId.d₀) (Subtype.ext I.homInvId.d₁),
    Edge.CompStruct.mk ⟨I.invHomId.simplex, hS2⟩ (Subtype.ext I.invHomId.d₂)
      (Subtype.ext I.invHomId.d₀) (Subtype.ext I.invHomId.d₁)⟩⟩⟩

/-! ### Section 2: `prLKappa`, `prRKappa`, `largeCatRexKappa`, and `Cat∞^{Rex(κ)} = \widehat{Cat}_∞^{Rex(κ)} ∩ Cat∞` -/

private theorem prRKappa_id (κ : Cardinal.{u}) (C : SmallQuasicategory.{max u v})
    (hC : IsKappaCompactlyGeneratedQuasicategory.{u, max u v} C.1 κ) :
    IsSmallKappaContinuous.{max u v, u, u} (𝟙 C.1) κ ∧ PreservesSmallLimitDiagrams.{u} (𝟙 C.1) :=
  ⟨⟨hC.2.1, C.2, fun {K} _ _ c hc ↦
      (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc⟩,
    fun {K} _ q hq ↦ (congrArg (IsLimitDiagram (K := K)) (Category.comp_id q)).mpr hq⟩

private theorem prLKappa_id (κ : Cardinal.{u}) (C : SmallQuasicategory.{max u v})
    (_ : IsKappaCompactlyGeneratedQuasicategory.{u, max u v} C.1 κ) :
    PresheafAmbient.PreservesSmallColimits.{u} (𝟙 C.1) ∧
      ∀ x : C.1 _⦋0⦌, IsKappaCompactObject.{max u v, u, u} κ x →
        IsKappaCompactObject.{max u v, u, u} κ (NatTrans.app (𝟙 C.1) (op ⦋0⦌) x) :=
  ⟨preservesSmallColimits_id.{u, max u v} C.1, fun _ hx ↦ hx⟩

/-- The objects and functors of `Pr^R_κ` are closed under identities and composition, so they form
a simplicial subcategory of `catInfinitySimplicial.{max u v}`. -/
theorem prRKappa_isSimplicialSubcategoryData (κ : Cardinal.{u}) :
    IsSimplicialSubcategoryData (C := catInfinitySimplicial.{max u v})
      (fun C ↦ IsKappaCompactlyGeneratedQuasicategory.{u, max u v} C.1 κ)
      (catInfinity.vertexPredicate fun _ _ G ↦
        IsSmallKappaContinuous.{max u v, u, u} G κ ∧ PreservesSmallLimitDiagrams.{u} G) :=
  catInfinity.isSimplicialSubcategoryData (prRKappa_id κ)
    (fun _ _ _ _ _ hf hg ↦ ⟨hf.1.comp hg.1, fun q hq ↦
      (congrArg IsLimitDiagram (Category.assoc q _ _)).mp (hg.2 _ (hf.2 _ hq))⟩)

/-- **HTT Definition 5.5.7.5 (simplicial form).** The simplicial subcategory of
`catInfinitySimplicial` underlying `Pr^R_κ`. -/
abbrev prRKappaSimplicial (κ : Cardinal.{u}) : SmallSimplicialCategory.{max u v + 1} :=
  (prRKappa_isSimplicialSubcategoryData.{u, v} κ).simplicialSubcategory

/-- The simplicial nerve of `prRKappaSimplicial κ` is isomorphic to `prRKappa κ` over
`catInfinity`. -/
@[expose] def prRKappaNerveIso (κ : Cardinal.{u}) :
    simplicialNerveFunctor.obj (prRKappaSimplicial.{u, v} κ) ≅
      (prRKappa.{u, v} κ : SSet.{max u v + 1}) :=
  (prRKappa_isSimplicialSubcategoryData.{u, v} κ).simplicialSubcategoryNerveIso

theorem prRKappaNerveIso_hom_ι (κ : Cardinal.{u}) :
    (prRKappaNerveIso.{u, v} κ).hom ≫ (prRKappa.{u, v} κ).ι =
      simplicialNerveFunctor.map
        (prRKappa_isSimplicialSubcategoryData.{u, v} κ).simplicialSubcategoryInclusion :=
  (prRKappa_isSimplicialSubcategoryData.{u, v} κ).simplicialSubcategoryNerveIso_hom_ι

private theorem isKappaCompactObject_of_areHomotopic {C D : SSet.{w}} [D.Quasicategory]
    {F G : C ⟶ D} (h : AreHomotopic F G) {κ : Cardinal.{u}} {x : C _⦋0⦌}
    (hx : IsKappaCompactObject.{w, u, u} κ (F.app (op ⦋0⦌) x)) :
    IsKappaCompactObject.{w, u, u} κ (G.app (op ⦋0⦌) x) := by
  obtain ⟨β, hβ⟩ := h.exists_homotopy
  let e : D.Edge (F.app (op ⦋0⦌) x) (G.app (op ⦋0⦌) x) :=
    Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy x
  have heIso : IsIso (HomotopyCategory.homMk e) := hβ x
  exact hx.of_iso (@asIso _ _ _ _ (HomotopyCategory.homMk e) heIso)

/-- `prLKappa.{u, v} κ` is a quasicategory. -/
theorem quasicategory_prLKappa (κ : Cardinal.{u}) :
    (prLKappa.{u, v} κ : SSet.{max u v + 1}).Quasicategory :=
  quasicategory_catInfinitySubcategory (prLKappa_id κ)
    (fun _ _ _ _ _ hf hg ↦ ⟨preservesSmallColimits_comp hf.1 hg.1, fun x hx ↦ hg.2 _ (hf.2 x hx)⟩)
    (fun {C D} _ _ {_ _} hfg hf ↦
      let : C.1.Quasicategory := C.2
      let : D.1.Quasicategory := D.2
      ⟨(preservesSmallColimits_iff_of_areHomotopic hfg).1 hf.1,
        fun x hx ↦ isKappaCompactObject_of_areHomotopic hfg (hf.2 x hx)⟩)

/-- `largePrLKappa.{u} κ` is a quasicategory. -/
theorem quasicategory_largePrLKappa (κ : Cardinal.{u}) :
    (largePrLKappa.{u} κ : SSet.{u + 2}).Quasicategory :=
  quasicategory_prLKappa.{u, u + 1} κ

/-- `prRKappa.{u, v} κ` is a quasicategory. -/
theorem quasicategory_prRKappa (κ : Cardinal.{u}) :
    (prRKappa.{u, v} κ : SSet.{max u v + 1}).Quasicategory :=
  quasicategory_catInfinitySubcategory (prRKappa_id κ)
    (fun _ _ _ _ _ hf hg ↦ ⟨hf.1.comp hg.1, fun q hq ↦
      (congrArg IsLimitDiagram (Category.assoc q _ _)).mp (hg.2 _ (hf.2 _ hq))⟩)
    (fun {C D} _ _ {_ _} hfg hf ↦
      let : C.1.Quasicategory := C.2
      let : D.1.Quasicategory := D.2
      ⟨(IsSmallKappaContinuous.iff_of_areHomotopic hfg).1 hf.1,
        fun q hq ↦ (isLimitDiagram_iff_of_areHomotopic (hfg.comp_left q)).1 (hf.2 q hq)⟩)

/-- `largePrRKappa.{u} κ` is a quasicategory. -/
theorem quasicategory_largePrRKappa (κ : Cardinal.{u}) :
    (largePrRKappa.{u} κ : SSet.{u + 2}).Quasicategory :=
  quasicategory_prRKappa.{u, u + 1} κ

/-- `Pr^L_κ` is edge-determined inside `catInfinity`. -/
theorem prLKappa_isEdgeDetermined (κ : Cardinal.{u}) :
    IsEdgeDeterminedSubcomplex (prLKappa.{u, v} κ) :=
  catInfinitySubcategory_isEdgeDetermined _ _

/-- `Pr^L_κ` is a subcategory of `Pr^L` (`prLAt`). -/
theorem prLKappa_le_prLAt (κ : Cardinal.{u}) :
    prLKappa.{u, v} κ ≤ prLAt.{u, v} := by
  rw [prLAt_eq_catInfinitySubcategory]
  exact catInfinitySubcategory_mono (fun _ h ↦ h.1) (fun _ _ _ h ↦ h.1)

/-- `largePrLKappa.{u} κ` is a subcategory of `prL.{u}`. -/
theorem largePrLKappa_le_prL (κ : Cardinal.{u}) :
    largePrLKappa.{u} κ ≤ prL.{u} :=
  prLKappa_le_prLAt.{u, u + 1} κ

/-- `largePrRKappa.{u} κ` is a subcategory of `prR.{u}`. -/
theorem largePrRKappa_le_prR (κ : Cardinal.{u}) :
    largePrRKappa.{u} κ ≤ prR.{u} :=
  prRKappa_le_prR.{u, u + 1} κ

/-- Vertex membership in `prLKappa`: a vertex of `catInfinity` lies in `prLKappa κ` if and only if
it represents a `κ`-compactly generated quasicategory. -/
theorem mem_prLKappa_zero_iff (κ : Cardinal.{u}) (x : catInfinity.{max u v} _⦋0⦌) :
    x ∈ (prLKappa.{u, v} κ).obj (op ⦋0⦌) ↔
      IsKappaCompactlyGeneratedQuasicategory.{u, max u v} (catInfinity.vertexEquiv x).1 κ :=
  mem_catInfinitySubcategory_zero_iff (prLKappa_id κ) x

/-- Edge membership in `prLKappa`: a functor `F : C.1 ⟶ D.1` gives an edge of `prLKappa κ` if and
only if `C` and `D` are `κ`-compactly generated and `F` preserves `u`-small colimits and
`κ`-compact objects. -/
theorem mem_prLKappa_edgeEquiv_symm_iff (κ : Cardinal.{u}) {C D : SmallQuasicategory.{max u v}}
    (F : C.1 ⟶ D.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm F).val ∈ (prLKappa.{u, v} κ).obj (op ⦋1⦌) ↔
      IsKappaCompactlyGeneratedQuasicategory.{u, max u v} C.1 κ ∧
      IsKappaCompactlyGeneratedQuasicategory.{u, max u v} D.1 κ ∧
      PresheafAmbient.PreservesSmallColimits.{u} F ∧
      (∀ x : C.1 _⦋0⦌, IsKappaCompactObject.{max u v, u, u} κ x →
        IsKappaCompactObject.{max u v, u, u} κ (F.app (op ⦋0⦌) x)) := by
  refine (mem_catInfinitySubcategory_one_iff (prLKappa_id κ)
    ((catInfinity.edgeEquiv C D).symm F)).trans ?_
  rw [Equiv.apply_symm_apply]

/-- Vertex membership in `prRKappa`: a vertex of `catInfinity` lies in `prRKappa κ` if and only if
it represents a `κ`-compactly generated quasicategory. -/
theorem mem_prRKappa_zero_iff (κ : Cardinal.{u}) (x : catInfinity.{max u v} _⦋0⦌) :
    x ∈ (prRKappa.{u, v} κ).obj (op ⦋0⦌) ↔
      IsKappaCompactlyGeneratedQuasicategory.{u, max u v} (catInfinity.vertexEquiv x).1 κ :=
  mem_catInfinitySubcategory_zero_iff (prRKappa_id κ) x

/-- Edge membership in `prRKappa`: a functor `G : C.1 ⟶ D.1` gives an edge of `prRKappa κ` if and
only if `C` and `D` are `κ`-compactly generated and `G` is `κ`-continuous and preserves `u`-small
limit diagrams. -/
theorem mem_prRKappa_edgeEquiv_symm_iff (κ : Cardinal.{u}) {C D : SmallQuasicategory.{max u v}}
    (G : C.1 ⟶ D.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm G).val ∈ (prRKappa.{u, v} κ).obj (op ⦋1⦌) ↔
      IsKappaCompactlyGeneratedQuasicategory.{u, max u v} C.1 κ ∧
      IsKappaCompactlyGeneratedQuasicategory.{u, max u v} D.1 κ ∧
      IsSmallKappaContinuous.{max u v, u, u} G κ ∧
      PreservesSmallLimitDiagrams.{u} G := by
  refine (mem_catInfinitySubcategory_one_iff (prRKappa_id κ)
    ((catInfinity.edgeEquiv C D).symm G)).trans ?_
  rw [Equiv.apply_symm_apply]

/-- **HTT Notation 5.5.7.7 (large `Rex(κ)` form).** `\widehat{Cat}_∞^{Rex(κ)} ⊆ \widehat{Cat}_∞`:
the subcategory of `largeCatInfinity.{u}` whose objects have `κ`-small colimits and whose
morphisms preserve `κ`-small colimits. -/
abbrev largeCatRexKappa (κ : Cardinal.{u}) : (largeCatInfinity.{u}).Subcomplex :=
  catRexKappa.{u, u + 1} κ

private theorem catRexKappa_id (κ : Cardinal.{u}) (C : SmallQuasicategory.{w})
    (_ : HasKappaSmallColimits C.1 κ) : PreservesKappaSmallColimits (𝟙 C.1) κ :=
  (preservesKappaSmallColimits_iff_isColimitDiagram (𝟙 C.1) κ).2 fun _ _ q hq ↦
    (congrArg IsColimitDiagram (Category.comp_id q)).mpr hq

private theorem catRexKappa_comp (κ : Cardinal.{u}) {C D E : SmallQuasicategory.{w}}
    (f : C.1 ⟶ D.1) (g : D.1 ⟶ E.1)
    (hf : PreservesKappaSmallColimits f κ) (hg : PreservesKappaSmallColimits g κ) :
    PreservesKappaSmallColimits (f ≫ g) κ :=
  (preservesKappaSmallColimits_iff_isColimitDiagram (f ≫ g) κ).2
    fun _ hK q hq ↦ (congrArg IsColimitDiagram (Category.assoc q f g)).mp
      ((preservesKappaSmallColimits_iff_isColimitDiagram g κ).1 hg hK (q ≫ f)
        ((preservesKappaSmallColimits_iff_isColimitDiagram f κ).1 hf hK q hq))

/-- `catRexKappa.{u, w} κ` is a quasicategory. -/
theorem quasicategory_catRexKappa (κ : Cardinal.{u}) :
    (catRexKappa.{u, w} κ : SSet.{w + 1}).Quasicategory :=
  quasicategory_catInfinitySubcategory (catRexKappa_id κ)
    (fun _ _ _ f g hf hg ↦ catRexKappa_comp κ f g hf hg)
    (fun {_ D} _ _ {f g} hfg hf ↦
      let : D.1.Quasicategory := D.2
      (preservesKappaSmallColimits_iff_isColimitDiagram g κ).2 fun _ hK q hq ↦
        (isColimitDiagram_iff_of_areHomotopic (hfg.comp_left q)).1
          ((preservesKappaSmallColimits_iff_isColimitDiagram f κ).1 hf hK q hq))

/-- `largeCatRexKappa.{u} κ` is a quasicategory. -/
theorem quasicategory_largeCatRexKappa (κ : Cardinal.{u}) :
    (largeCatRexKappa.{u} κ : SSet.{u + 2}).Quasicategory :=
  quasicategory_catRexKappa.{u, u + 1} κ

/-- The replete full subcategory `Cat_∞ ⊆ \widehat{Cat}_∞` of `largeCatInfinity.{u}` spanned by
the essentially `u`-small `∞`-categories. -/
@[expose] def essSmallCatSubcomplex : (largeCatInfinity.{u}).Subcomplex :=
  catInfinitySubcategory.{u + 1}
    (fun C ↦ IsEssentiallySmallQuasicategory.{u} C.1)
    (fun _ _ _ ↦ True)

/-- `essSmallCatSubcomplex.{u}` is a quasicategory. -/
theorem quasicategory_essSmallCatSubcomplex :
    (essSmallCatSubcomplex.{u} : SSet.{u + 2}).Quasicategory :=
  quasicategory_catInfinitySubcategory (fun _ _ ↦ trivial) (fun _ _ _ _ _ _ _ ↦ trivial)
    (fun {_ _} _ _ {_ _} _ _ ↦ trivial)

/-- **HTT Notation 5.5.7.7 (replete intersection model of `Cat_∞^{Rex(κ)}`).** The subcategory of
`largeCatInfinity.{u}` whose objects are essentially `u`-small `∞`-categories admitting `κ`-small
colimits and whose morphisms preserve `κ`-small colimits. -/
@[expose] def essSmallCatRexKappa (κ : Cardinal.{u}) : (largeCatInfinity.{u}).Subcomplex :=
  catInfinitySubcategory.{u + 1}
    (fun C ↦ HasKappaSmallColimits C.1 κ ∧ IsEssentiallySmallQuasicategory.{u} C.1)
    (fun _ _ F ↦ PreservesKappaSmallColimits F κ)

/-- `essSmallCatRexKappa.{u} κ` is a quasicategory. -/
theorem quasicategory_essSmallCatRexKappa (κ : Cardinal.{u}) :
    (essSmallCatRexKappa.{u} κ : SSet.{u + 2}).Quasicategory :=
  quasicategory_catInfinitySubcategory (fun C hC ↦ catRexKappa_id κ C hC.1)
    (fun _ _ _ f g hf hg ↦ catRexKappa_comp κ f g hf hg)
    (fun {_ D} _ _ {f g} hfg hf ↦
      let : D.1.Quasicategory := D.2
      (preservesKappaSmallColimits_iff_isColimitDiagram g κ).2 fun _ hK q hq ↦
        (isColimitDiagram_iff_of_areHomotopic (hfg.comp_left q)).1
          ((preservesKappaSmallColimits_iff_isColimitDiagram f κ).1 hf hK q hq))

/-- **HTT Notation 5.5.7.7 (`Cat_∞^{Rex(κ)} = \widehat{Cat}_∞^{Rex(κ)} ∩ Cat_∞`).** Inside
`largeCatInfinity.{u}`, `essSmallCatRexKappa κ` is the literal subcomplex intersection of
`largeCatRexKappa κ` (`\widehat{Cat}_∞^{Rex(κ)}`) and `essSmallCatSubcomplex` (`Cat_∞`). -/
theorem essSmallCatRexKappa_eq_inf (κ : Cardinal.{u}) :
    essSmallCatRexKappa.{u} κ = largeCatRexKappa.{u} κ ⊓ essSmallCatSubcomplex.{u} := by
  ext n σ
  exact ⟨fun ⟨hV, hE⟩ ↦ ⟨⟨fun i ↦ (hV i).1, hE⟩, ⟨fun i ↦ (hV i).2, fun _ _ _ _ _ ↦ trivial⟩⟩,
    fun ⟨⟨hV₁, hE₁⟩, ⟨hV₂, _⟩⟩ ↦ ⟨fun i ↦ ⟨hV₁ i, hV₂ i⟩, hE₁⟩⟩

private abbrev uliftSmallQuasicategory (C : SmallQuasicategory.{u}) : SmallQuasicategory.{u + 1} :=
  ⟨catInfinity.lift C, inferInstance⟩

private def uliftCatHomIso (C D : SmallQuasicategory.{u}) :
    ((SSet.uliftFunctor.{u + 2, u + 1}).obj (C ⟶[SSet.{u + 1}] D)) ≅
      (uliftSmallQuasicategory C ⟶[SSet.{u + 2}] uliftSmallQuasicategory D) :=
  (SSet.uliftFunctor.{u + 2, u + 1}).mapIso (catInfinity.homIsoEquivalenceCore C D) ≪≫
    (catInfinity.homIsoULiftEquivalenceCore (uliftSmallQuasicategory C)
      (uliftSmallQuasicategory D)).symm

private theorem uliftCatHomIso_hom_homInclusion (C D : SmallQuasicategory.{u}) :
    (uliftCatHomIso C D).hom ≫
        catInfinity.homInclusion (uliftSmallQuasicategory C) (uliftSmallQuasicategory D) =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (catInfinity.homInclusion C D) ≫
        simplicialULiftExpComparison.{u + 1, u + 2} (catInfinity.lift C) (catInfinity.lift D) := by
  dsimp only [uliftCatHomIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Category.assoc, ← catInfinity.homIsoULiftEquivalenceCore_hom_comp
      (uliftSmallQuasicategory C) (uliftSmallQuasicategory D),
    Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp_assoc]
  rfl

private theorem uncurry_uliftMap_simplicialULiftExpComparison_local {X Y T : SSet.{u + 1}}
    (a : T ⟶ (ihom X).obj Y) :
    uncurry ((SSet.uliftFunctor.{u + 2, u + 1}).map a ≫
        simplicialULiftExpComparison.{u + 1, u + 2} X Y) =
      Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1} X T ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (uncurry a) := by
  rw [MonoidalClosed.uncurry_natural_left, simplicialULiftExpComparison,
    MonoidalClosed.uncurry_curry, Functor.LaxMonoidal.μ_natural_right_assoc,
    ← CategoryTheory.Functor.map_comp, ← MonoidalClosed.uncurry_eq]

section LocalUliftNerve

attribute [local instance] coherentYonedaLiftObjectEnrichment

private abbrev localThick (d : SimplexCategory) : SmallSimplicialCategory.{w} :=
  cosimplicialThickening.{w}.obj d

private def localRelabel {A B : SmallSimplicialCategory.{w}} (F : A ⟶ B) :
    EnrichedFunctor SSet.{w} A (ULift.{w + 1} B) where
  obj x := ULift.up (F.obj x)
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

private def localRelabelMap {A B : SmallSimplicialCategory.{w}} (F : A ⟶ B) :
    EnrichedFunctor SSet.{w} (ULift.{w + 1} A) (ULift.{w + 1} B) where
  obj x := ULift.up (F.obj x.down)
  map x y := F.map x.down y.down
  map_id x := F.map_id x.down
  map_comp x y z := F.map_comp x.down y.down z.down

private def localLiftSimplicialMap {A B : SmallSimplicialCategory.{w}} (F : A ⟶ B) :
    coherentYonedaLift A ⟶ coherentYonedaLift B :=
  enrichedFunctorTransport (C := ULift.{w + 1} A) (D := ULift.{w + 1} B)
    SSet.uliftFunctor.{w + 1, w} (localRelabelMap F)

private def localRelabelEquiv (A B : SmallSimplicialCategory.{w}) :
    (A ⟶ B) ≃ EnrichedFunctor SSet.{w} A (ULift.{w + 1} B) :=
  ⟨localRelabel, fun F ↦ F.comp SSet.{w} (coherentYonedaLiftForgetObject B),
    fun _ ↦ EnrichedFunctor.ext SSet.{w} (fun _ ↦ rfl) (fun _ _ ↦ Category.comp_id _),
    fun _ ↦ EnrichedFunctor.ext SSet.{w} (fun _ ↦ rfl) (fun _ _ ↦ Category.comp_id _)⟩

private def localOrdinalComparison (d : SimplexCategory) :
    TransportEnrichment SSet.uliftFunctor.{w + 1, w} (localThick.{w} d) ≃ localThick.{w + 1} d where
  toFun x := ⟨⟨x.as.down⟩⟩
  invFun x := ⟨⟨x.as.down⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def localOrdinalPrecomp (B : SmallSimplicialCategory.{w}) (d : SimplexCategory) :=
  EnrichedFunctor.precompEquiv
    (C := TransportEnrichment SSet.uliftFunctor.{w + 1, w} (ULift.{w + 1} B))
    (uliftOrdinalEnrichedFunctor.{w, w + 1} d.len) (localOrdinalComparison.{w} d)
    (fun _ ↦ rfl) (fun x y ↦ by
      change IsIso (SimplicialThickening.uliftOrdinalHomIso.{w, w + 1} d.len x.as.down y.as.down).hom
      infer_instance)

private def localNerveSimplexEquiv (B : SmallSimplicialCategory.{w}) (d : SimplexCategoryᵒᵖ) :
    ((SSet.uliftFunctor.{w + 1, w}).obj (simplicialNerveFunctor.obj B)).obj d ≃
      (simplicialNerveFunctor.obj (coherentYonedaLift B)).obj d :=
  Equiv.ulift.trans ((localRelabelEquiv (localThick.{w} d.unop) B).trans
    ((enrichedFunctorTransportEquiv SSet.uliftFunctor.{w + 1, w} fullyFaithfulSSetULift).trans
      (localOrdinalPrecomp B d.unop).symm))

set_option backward.isDefEq.respectTransparency false in
private theorem localNerveSimplexEquiv_precomp (B : SmallSimplicialCategory.{w})
    (d : SimplexCategoryᵒᵖ)
    (x : ((SSet.uliftFunctor.{w + 1, w}).obj (simplicialNerveFunctor.obj B)).obj d) :
    localOrdinalPrecomp B d.unop (localNerveSimplexEquiv B d x) =
      enrichedFunctorTransport SSet.uliftFunctor.{w + 1, w} (localRelabel x.down) :=
  (localOrdinalPrecomp B d.unop).apply_symm_apply _

set_option backward.isDefEq.respectTransparency false in
private def localUliftNerveIso (B : SmallSimplicialCategory.{w}) :
    (SSet.uliftFunctor.{w + 1, w}).obj (simplicialNerveFunctor.obj B) ≅
      simplicialNerveFunctor.obj (coherentYonedaLift B) := by
  refine NatIso.ofComponents (fun d ↦ (localNerveSimplexEquiv B d).toIso) ?_
  intro d e f
  apply ConcreteCategory.hom_ext
  intro x
  change localNerveSimplexEquiv B e
      (((SSet.uliftFunctor.{w + 1, w}).obj (simplicialNerveFunctor.obj B)).map f x) =
    (cosimplicialThickening.{w + 1}.map f.unop).comp _ (localNerveSimplexEquiv B d x)
  apply (localOrdinalPrecomp B e.unop).injective
  rw [localNerveSimplexEquiv_precomp]
  have h := localNerveSimplexEquiv_precomp B d x
  simp only [localOrdinalPrecomp, EnrichedFunctor.precompEquiv_apply] at h ⊢
  rw [← EnrichedFunctor.comp_assoc]
  change _ = (((uliftOrdinalEnrichedFunctor.{w, w + 1} e.unop.len).comp _
    (SimplicialThickening.functor f.unop.toOrderHom.uliftMap)).comp _
      (localNerveSimplexEquiv B d x))
  rw [← uliftOrdinalEnrichedFunctor_naturality, EnrichedFunctor.comp_assoc, h]
  change enrichedFunctorTransport SSet.uliftFunctor.{w + 1, w}
      (localRelabel ((cosimplicialThickening.{w}.map f.unop).comp _ x.down)) =
    (enrichedFunctorTransport SSet.uliftFunctor.{w + 1, w}
      (cosimplicialThickening.{w}.map f.unop)).comp _
      (enrichedFunctorTransport SSet.uliftFunctor.{w + 1, w} (localRelabel x.down))
  rw [← enrichedFunctorTransport_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem localUliftNerveIso_naturality {A B : SmallSimplicialCategory.{w}} (F : A ⟶ B) :
    (SSet.uliftFunctor.{w + 1, w}).map (simplicialNerveFunctor.map F) ≫
        (localUliftNerveIso B).hom =
      (localUliftNerveIso A).hom ≫ simplicialNerveFunctor.map (localLiftSimplicialMap F) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  change localNerveSimplexEquiv B d (ULift.up (x.down.comp SSet.{w} F)) =
    (localNerveSimplexEquiv A d x).comp SSet.{w + 1} (localLiftSimplicialMap F)
  apply (localOrdinalPrecomp B d.unop).injective
  rw [localNerveSimplexEquiv_precomp]
  have h := localNerveSimplexEquiv_precomp A d x
  simp only [localOrdinalPrecomp, EnrichedFunctor.precompEquiv_apply] at h ⊢
  rw [← EnrichedFunctor.comp_assoc, h, localLiftSimplicialMap, ← enrichedFunctorTransport_comp]
  rfl

end LocalUliftNerve

section Section2SimplicialLift

set_option backward.isDefEq.respectTransparency false

private theorem uncurry_tensorHom_comp_local {X Y Z K L : SSet.{w}} (f : K ⟶ (ihom X).obj Y)
    (g : L ⟶ (ihom Y).obj Z) :
    MonoidalClosed.uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp X Y Z) =
      (α_ X K L).inv ≫ MonoidalClosed.uncurry f ▷ L ≫ MonoidalClosed.uncurry g := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry,
    MonoidalClosed.compTranspose_eq, MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  simp only [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    MonoidalCategory.associator_inv_naturality_right_assoc,
    MonoidalCategory.associator_inv_naturality_middle_assoc,
    MonoidalCategory.comp_whiskerRight, MonoidalCategory.whisker_exchange_assoc,
    Functor.id_obj]

private def uliftCatToLargeSimplicial :
    coherentYonedaLift catInfinitySimplicial.{u} ⟶ catInfinitySimplicial.{u + 1} where
  obj x := uliftSmallQuasicategory x.down
  map x y := (uliftCatHomIso x.down y.down).hom
  map_id x := by
      apply (cancel_mono (catInfinity.homInclusion (uliftSmallQuasicategory x.down)
        (uliftSmallQuasicategory x.down))).1
      rw [Category.assoc, uliftCatHomIso_hom_homInclusion, catInfinity.eId_homInclusion]
      change (Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 2, u + 1} ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (eId SSet.{u + 1} x.down)) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (catInfinity.homInclusion x.down x.down) ≫
          simplicialULiftExpComparison.{u + 1, u + 2}
            (catInfinity.lift x.down) (catInfinity.lift x.down) =
        MonoidalClosed.id ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift x.down))
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
        catInfinity.eId_homInclusion x.down]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, uncurry_uliftMap_simplicialULiftExpComparison_local]
      have hId1 : uncurry (MonoidalClosed.id (catInfinity.lift x.down)) =
          (ρ_ (catInfinity.lift x.down)).hom := MonoidalClosed.uncurry_curry _
      have hId2 : uncurry (MonoidalClosed.id
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift x.down))) =
          (ρ_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift x.down))).hom :=
        MonoidalClosed.uncurry_curry _
      rw [hId1, hId2]
      exact (Functor.LaxMonoidal.right_unitality SSet.uliftFunctor.{u + 2, u + 1}
        (catInfinity.lift x.down)).symm
  map_comp x y z := by
      apply (cancel_mono (catInfinity.homInclusion (uliftSmallQuasicategory x.down)
        (uliftSmallQuasicategory z.down))).1
      rw [Category.assoc, uliftCatHomIso_hom_homInclusion x.down z.down, Category.assoc,
        catInfinity.eComp_homInclusion,
        ← Category.assoc ((uliftCatHomIso x.down y.down).hom ⊗ₘ (uliftCatHomIso y.down z.down).hom),
        MonoidalCategory.tensorHom_comp_tensorHom,
        uliftCatHomIso_hom_homInclusion x.down y.down,
        uliftCatHomIso_hom_homInclusion y.down z.down]
      change (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1} _ _ ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (eComp SSet.{u + 1} x.down y.down z.down)) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map (catInfinity.homInclusion x.down z.down) ≫
          simplicialULiftExpComparison.{u + 1, u + 2}
            (catInfinity.lift x.down) (catInfinity.lift z.down) =
        (((SSet.uliftFunctor.{u + 2, u + 1}).map (catInfinity.homInclusion x.down y.down) ≫
            simplicialULiftExpComparison.{u + 1, u + 2}
              (catInfinity.lift x.down) (catInfinity.lift y.down)) ⊗ₘ
          ((SSet.uliftFunctor.{u + 2, u + 1}).map (catInfinity.homInclusion y.down z.down) ≫
            simplicialULiftExpComparison.{u + 1, u + 2}
              (catInfinity.lift y.down) (catInfinity.lift z.down))) ≫
          MonoidalClosed.comp
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift x.down))
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift y.down))
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift z.down))
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp_assoc,
        catInfinity.eComp_homInclusion x.down y.down z.down]
      apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left,
        uncurry_uliftMap_simplicialULiftExpComparison_local,
        uncurry_tensorHom_comp_local, uncurry_tensorHom_comp_local,
        uncurry_uliftMap_simplicialULiftExpComparison_local,
        uncurry_uliftMap_simplicialULiftExpComparison_local,
        MonoidalCategory.comp_whiskerRight_assoc,
        Functor.LaxMonoidal.μ_natural_left_assoc,
        ← CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_comp SSet.uliftFunctor.{u + 2, u + 1} (α_ _ _ _).inv]
      have hAssoc : (SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift x.down) ◁
            Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1}
              (x.down ⟶[SSet.{u + 1}] y.down) (y.down ⟶[SSet.{u + 1}] z.down) ≫
          Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1} (catInfinity.lift x.down)
            ((x.down ⟶[SSet.{u + 1}] y.down) ⊗ (y.down ⟶[SSet.{u + 1}] z.down)) ≫
          (SSet.uliftFunctor.{u + 2, u + 1}).map
            (α_ (catInfinity.lift x.down)
              (x.down ⟶[SSet.{u + 1}] y.down) (y.down ⟶[SSet.{u + 1}] z.down)).inv =
        (α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift x.down))
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj (x.down ⟶[SSet.{u + 1}] y.down))
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj (y.down ⟶[SSet.{u + 1}] z.down))).inv ≫
          Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1}
            (catInfinity.lift x.down) (x.down ⟶[SSet.{u + 1}] y.down) ▷
            (SSet.uliftFunctor.{u + 2, u + 1}).obj (y.down ⟶[SSet.{u + 1}] z.down) ≫
          Functor.LaxMonoidal.μ SSet.uliftFunctor.{u + 2, u + 1}
            (catInfinity.lift x.down ⊗ (x.down ⟶[SSet.{u + 1}] y.down))
            (y.down ⟶[SSet.{u + 1}] z.down) := by
        have h := Functor.LaxMonoidal.associativity SSet.uliftFunctor.{u + 2, u + 1}
          (catInfinity.lift x.down)
          (x.down ⟶[SSet.{u + 1}] y.down) (y.down ⟶[SSet.{u + 1}] z.down)
        apply (cancel_epi (α_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj (catInfinity.lift x.down))
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj (x.down ⟶[SSet.{u + 1}] y.down))
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj (y.down ⟶[SSet.{u + 1}] z.down))).hom).1
        apply (cancel_mono ((SSet.uliftFunctor.{u + 2, u + 1}).map
          (α_ (catInfinity.lift x.down)
            (x.down ⟶[SSet.{u + 1}] y.down) (y.down ⟶[SSet.{u + 1}] z.down)).hom)).1
        simp only [Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp,
          Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
        exact h.symm
      simpa only [Category.assoc] using congrArg
        (· ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map
          ((uncurry (catInfinity.homInclusion x.down y.down) ▷ _) ≫
            uncurry (catInfinity.homInclusion y.down z.down))) hAssoc

set_option backward.isDefEq.respectTransparency false in
private theorem uliftCatHomIso_vertex (C D : SmallQuasicategory.{u})
    (v : (C ⟶[SSet.{u + 1}] D) _⦋0⦌) :
    catInfinity.homVertexEquiv (uliftSmallQuasicategory C) (uliftSmallQuasicategory D)
        ((uliftCatHomIso C D).hom.app (op ⦋0⦌) (ULift.up v)) =
      (SSet.uliftFunctor.{u + 1, u}).map (catInfinity.homVertexEquiv C D v) := by
  let C' := uliftSmallQuasicategory C
  let D' := uliftSmallQuasicategory D
  let f := catInfinity.homVertexEquiv C D v
  let f' : C'.1 ⟶ D'.1 := (SSet.uliftFunctor.{u + 1, u}).map f
  let w := (uliftCatHomIso C D).hom.app (op ⦋0⦌) (ULift.up v)
  suffices h : (SSet.unitHomEquiv _).symm w = catInfinity.homPointEquiv C' D' f' by
    apply (catInfinity.homVertexEquiv C' D').symm.injective
    rw [Equiv.symm_apply_apply]
    change w = SSet.unitHomEquiv _ (catInfinity.homPointEquiv C' D' f')
    rw [← h, Equiv.apply_symm_apply]
  apply (cancel_mono (catInfinity.homInclusion C' D')).1
  have hUnit : (SSet.unitHomEquiv _).symm w =
      Functor.LaxMonoidal.ε SSet.uliftFunctor.{u + 2, u + 1} ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (catInfinity.homPointEquiv C D f) ≫
        (uliftCatHomIso C D).hom := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    apply Eq.symm
    change (uliftCatHomIso C D).hom.app (op ⦋0⦌)
      (ULift.up ((SSet.unitHomEquiv _ (catInfinity.homPointEquiv C D f)))) = w
    have hv : SSet.unitHomEquiv _ (catInfinity.homPointEquiv C D f) = v :=
      (catInfinity.homVertexEquiv C D).symm_apply_apply v
    rw [hv]
  rw [hUnit, Category.assoc, Category.assoc, uliftCatHomIso_hom_homInclusion,
    ← CategoryTheory.Functor.map_comp_assoc, catInfinity.homPointEquiv_homInclusion,
    catInfinity.homPointEquiv_homInclusion]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, uncurry_uliftMap_simplicialULiftExpComparison_local]
  have h1 : uncurry (curry' f') = (ρ_ C'.1).hom ≫ f' := MonoidalClosed.uncurry_curry _
  have h2 : uncurry (curry' ((SSet.uliftFunctor.{u + 2, u + 1}).map f')) =
      (ρ_ ((SSet.uliftFunctor.{u + 2, u + 1}).obj C'.1)).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map f' := MonoidalClosed.uncurry_curry _
  rw [h1, h2, CategoryTheory.Functor.map_comp]
  have hRU := (Functor.LaxMonoidal.right_unitality SSet.uliftFunctor.{u + 2, u + 1} C'.1).symm
  simpa only [Category.assoc] using
    congrArg (· ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map f') hRU

/-- The canonical functor `(catInfinity.{u})↑ ⟶ largeCatInfinity.{u}` sending each small
quasicategory `C₀` to its universe lift `C₀↑`. -/
def uliftCatInfinityToLarge :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} ⟶ largeCatInfinity.{u} :=
  (localUliftNerveIso catInfinitySimplicial.{u}).hom ≫
    simplicialNerveFunctor.map uliftCatToLargeSimplicial.{u}

end Section2SimplicialLift

private theorem small_of_isKappaSmall_card {K : SSet.{u + 1}} {κ : Cardinal.{u}}
    (hK : IsKappaSmall K κ) : FunctorToTypes.Small.{u} K := by
  have : Small.{u} K.N := (show HasCardinalLT K.N κ from hK).small
  intro d
  let f : (Σ x : K.N, d.unop ⟶ ⦋x.dim⦌) → K.obj d := fun ⟨x, a⟩ ↦ K.map a.op x.simplex
  apply small_of_surjective (f := f)
  obtain ⟨⟨n⟩⟩ := d
  intro x
  obtain ⟨m, a, _, y, hy⟩ := K.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk y.val y.property, a⟩, hy.symm⟩

private theorem hasKappaSmallColimits_iff_admits_local {C : SSet.{w}} {κ : Cardinal.{u}} :
    HasKappaSmallColimits C κ ↔
      AdmitsColimitsIndexedBy (fun K : SSet.{w} ↦ IsKappaSmall K κ) C := by
  constructor
  · intro h K hK d
    obtain ⟨c, hc⟩ := h hK d
    let q := (simplicialUndercategoryVertexEquiv d
      ((simplicialUndercategoryIsoShared d).inv.app (op ⦋0⦌) c)).val
    have hq_base : simplicialJoinInl K (Δ[0] : SSet.{w}) ≫ q = d :=
      (simplicialUndercategoryVertexEquiv d _).property
    have hq_colim : IsColimitDiagram q :=
      (isInfinityColimit_iff_isColimitDiagram d _).1
        ((isInfinityColimit_iff_isColimitCocone d _).2 (by simpa using hc))
    exact ⟨q, hq_base, hq_colim⟩
  · intro h K hK d
    obtain ⟨q, hq_base, hq_colim⟩ := h hK d
    let c₀ := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hq_base⟩
    exact ⟨(simplicialUndercategoryIsoShared d).hom.app (op ⦋0⦌) c₀,
      (isInfinityColimit_iff_isColimitCocone d c₀).1
        ((isInfinityColimit_iff_isColimitDiagram d c₀).2 (by simpa [c₀] using hq_colim))⟩

private theorem hasKappaSmallColimits_of_categoricalEquivalences_local {C D : SSet.{w}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : SSet.categoricalEquivalences e)
    {κ : Cardinal.{u}} (hC : HasKappaSmallColimits C κ) : HasKappaSmallColimits D κ :=
  hasKappaSmallColimits_iff_admits_local.2
    (AdmitsColimitsIndexedBy.of_categoricalEquivalences he
      (hasKappaSmallColimits_iff_admits_local.1 hC))

private theorem preservesKappaSmallColimits_of_categoricalEquivalences_local {A B : SSet.{w}}
    [A.Quasicategory] [B.Quasicategory] {e : A ⟶ B} (he : SSet.categoricalEquivalences e)
    (κ : Cardinal.{u}) : PreservesKappaSmallColimits e κ := by
  rw [preservesKappaSmallColimits_iff_isColimitDiagram]
  intro _ _ q hq
  exact (isColimitDiagram_comp_iff_of_categoricalEquivalences he q).2 hq

private theorem hasKappaSmallColimits_ulift_iff (C : SSet.{u}) [C.Quasicategory]
    (κ : Cardinal.{u}) :
    HasKappaSmallColimits ((SSet.uliftFunctor.{u + 1, u}).obj C) κ ↔
      HasKappaSmallColimits C κ := by
  let : (IndAmbient.lift.{u, u + 1}.obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  constructor
  · intro h K hK p
    have hKL : IsKappaSmall (IndAmbient.lift.{u, u + 1}.obj K) κ :=
      (isKappaSmall_ulift_iff K κ).2 hK
    obtain ⟨c, hc⟩ := h hKL (IndAmbient.lift.{u, u + 1}.map p)
    let qL := (simplicialUndercategoryVertexEquiv (IndAmbient.lift.{u, u + 1}.map p)
      ((simplicialUndercategoryIsoShared (IndAmbient.lift.{u, u + 1}.map p)).inv.app
        (op ⦋0⦌) c)).val
    have hqL_base : simplicialRightConeDiagram.app (IndAmbient.lift.{u, u + 1}.obj K) ≫ qL =
        IndAmbient.lift.{u, u + 1}.map p :=
      (simplicialUndercategoryVertexEquiv (IndAmbient.lift.{u, u + 1}.map p) _).property
    have hqL_colim : IsColimitDiagram qL :=
      (isInfinityColimit_iff_isColimitDiagram (IndAmbient.lift.{u, u + 1}.map p) _).1
        ((isInfinityColimit_iff_isColimitCocone (IndAmbient.lift.{u, u + 1}.map p) _).2
          (by simpa using hc))
    let q : simplicialRightCone K ⟶ C := IndAmbient.descendCone.{u, u + 1} qL
    have hq_map : IndAmbient.liftCone.{u, u + 1} q = qL :=
      IndAmbient.liftCone_descendCone.{u, u + 1} qL
    have hq_base : simplicialRightConeDiagram.app K ≫ q = p := by
      apply (fullyFaithfulSSetULift.{u, u + 1}).map_injective
      change IndAmbient.lift.{u, u + 1}.map (simplicialRightConeDiagram.app K ≫ q) =
        IndAmbient.lift.{u, u + 1}.map p
      rw [← IndAmbient.liftCone_diagram.{u, u + 1} q, hq_map, hqL_base]
    have hq_colim : IsColimitDiagram q :=
      (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} q).1 (hq_map ▸ hqL_colim)
    let c₀ := (simplicialUndercategoryVertexEquiv p).symm ⟨q, hq_base⟩
    exact ⟨(simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌) c₀,
      (isInfinityColimit_iff_isColimitCocone p c₀).1
        ((isInfinityColimit_iff_isColimitDiagram p c₀).2 (by simpa [c₀] using hq_colim))⟩
  · intro h K hK p
    have : FunctorToTypes.Small.{u} K := small_of_isKappaSmall_card hK
    let e : IndAmbient.lift.{u, u + 1}.obj (FunctorToTypes.shrink.{u} K) ≅ K :=
      IndAmbient.shrinkLiftIso.{u, u + 1} K
    let J := FunctorToTypes.shrink.{u} K
    have hJ : IsKappaSmall J κ := (isKappaSmall_ulift_iff J κ).1 (hK.of_mono e.hom)
    let p₀ : J ⟶ C := (fullyFaithfulSSetULift.{u, u + 1}).preimage (e.hom ≫ p)
    obtain ⟨c₀, hc₀⟩ := h hJ p₀
    let q₀ := (simplicialUndercategoryVertexEquiv p₀
      ((simplicialUndercategoryIsoShared p₀).inv.app (op ⦋0⦌) c₀)).val
    have hq₀_base : simplicialRightConeDiagram.app J ≫ q₀ = p₀ :=
      (simplicialUndercategoryVertexEquiv p₀ _).property
    have hq₀_colim : IsColimitDiagram q₀ :=
      (isInfinityColimit_iff_isColimitDiagram p₀ _).1
        ((isInfinityColimit_iff_isColimitCocone p₀ _).2 (by simpa using hc₀))
    let q : simplicialRightCone K ⟶ IndAmbient.lift.{u, u + 1}.obj C :=
      simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u, u + 1} q₀
    have hq_base : simplicialRightConeDiagram.app K ≫ q = p := by
      have hn : e.inv ≫ simplicialRightConeDiagram.app (IndAmbient.lift.{u, u + 1}.obj J) =
          simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map e.inv :=
        simplicialRightConeDiagram.naturality e.inv
      have h1 : simplicialRightConeDiagram.app (IndAmbient.lift.{u, u + 1}.obj J) ≫
          IndAmbient.liftCone.{u, u + 1} q₀ = e.hom ≫ p :=
        (IndAmbient.liftCone_diagram.{u, u + 1} q₀).trans
          ((congrArg IndAmbient.lift.{u, u + 1}.map hq₀_base).trans
            (Functor.FullyFaithful.map_preimage _ _))
      calc simplicialRightConeDiagram.app K ≫ q
          = (simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map e.inv) ≫
              IndAmbient.liftCone.{u, u + 1} q₀ := (Category.assoc _ _ _).symm
        _ = e.inv ≫ (simplicialRightConeDiagram.app (IndAmbient.lift.{u, u + 1}.obj J) ≫
              IndAmbient.liftCone.{u, u + 1} q₀) := by rw [← hn, Category.assoc]
        _ = p := by rw [h1, Iso.inv_hom_id_assoc]
    have h2 : simplicialRightConeFunctor.map e.hom ≫ q = IndAmbient.liftCone.{u, u + 1} q₀ := by
      change simplicialRightConeFunctor.map e.hom ≫
        (simplicialRightConeFunctor.map e.inv ≫ IndAmbient.liftCone.{u, u + 1} q₀) = _
      rw [← Category.assoc, ← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    have hq_colim : IsColimitDiagram q := by
      refine (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) q).2 ?_
      have h3 := (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} q₀).2 hq₀_colim
      rwa [← h2] at h3
    let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, hq_base⟩
    exact ⟨(simplicialUndercategoryIsoShared p).hom.app (op ⦋0⦌) c,
      (isInfinityColimit_iff_isColimitCocone p c).1
        ((isInfinityColimit_iff_isColimitDiagram p c).2 (by simpa [c] using hq_colim))⟩

set_option backward.isDefEq.respectTransparency false in
private theorem preservesKappaSmallColimits_ulift_iff {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) (κ : Cardinal.{u}) :
    PreservesKappaSmallColimits ((SSet.uliftFunctor.{u + 1, u}).map f) κ ↔
      PreservesKappaSmallColimits f κ := by
  let : (IndAmbient.lift.{u, u + 1}.obj B).Quasicategory :=
    (quasicategory_ulift_iff B).2 inferInstance
  constructor
  · intro hf
    rw [preservesKappaSmallColimits_iff_isColimitDiagram] at hf ⊢
    intro K hK q hq
    have hKL : IsKappaSmall (IndAmbient.lift.{u, u + 1}.obj K) κ :=
      (isKappaSmall_ulift_iff K κ).2 hK
    have h1 := hf hKL (IndAmbient.liftCone.{u, u + 1} q)
      ((IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} q).2 hq)
    have hComp : IndAmbient.liftCone.{u, u + 1} q ≫ IndAmbient.lift.{u, u + 1}.map f =
        IndAmbient.liftCone.{u, u + 1} (q ≫ f) := by
      dsimp only [IndAmbient.liftCone]
      rw [Category.assoc, ← Functor.map_comp]
    change IsColimitDiagram (IndAmbient.liftCone.{u, u + 1} q ≫ IndAmbient.lift.{u, u + 1}.map f) at h1
    rw [hComp] at h1
    exact (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} (q ≫ f)).1 h1
  · intro hf
    exact ColimitCompletion.preservesKappaSmallColimits_lift_map.{u, u, u + 1} hf fun _ hK ↦
      small_of_isKappaSmall_card hK

section Section2RexEquivalence

set_option backward.isDefEq.respectTransparency false

private theorem catRexKappa_isSimplicialSubcategoryData (κ : Cardinal.{u}) :
    IsSimplicialSubcategoryData (C := catInfinitySimplicial.{w})
      (fun C ↦ HasKappaSmallColimits C.1 κ)
      (catInfinity.vertexPredicate fun _ _ F ↦ PreservesKappaSmallColimits F κ) :=
  catInfinity.isSimplicialSubcategoryData (catRexKappa_id κ)
    (fun _ _ _ f g hf hg ↦ catRexKappa_comp κ f g hf hg)

private theorem essSmallCatRexKappa_isSimplicialSubcategoryData (κ : Cardinal.{u}) :
    IsSimplicialSubcategoryData (C := catInfinitySimplicial.{u + 1})
      (fun C ↦ HasKappaSmallColimits C.1 κ ∧ IsEssentiallySmallQuasicategory.{u} C.1)
      (catInfinity.vertexPredicate fun _ _ F ↦ PreservesKappaSmallColimits F κ) :=
  catInfinity.isSimplicialSubcategoryData (fun C hC ↦ catRexKappa_id κ C hC.1)
    (fun _ _ _ f g hf hg ↦ catRexKappa_comp κ f g hf hg)

private theorem essSmallCatSubcomplex_isSimplicialSubcategoryData :
    IsSimplicialSubcategoryData (C := catInfinitySimplicial.{u + 1})
      (fun C ↦ IsEssentiallySmallQuasicategory.{u} C.1)
      (catInfinity.vertexPredicate fun _ _ _ ↦ True) :=
  catInfinity.isSimplicialSubcategoryData (fun _ _ ↦ trivial) (fun _ _ _ _ _ _ _ ↦ trivial)

private def uliftVertexSpannedSubcomplexIso {H : SSet.{u + 1}} (R : H _⦋0⦌ → Prop) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (vertexSpannedSubcomplex R : SSet.{u + 1}) ≅
      ((vertexSpannedSubcomplex
        fun v : ((SSet.uliftFunctor.{u + 2, u + 1}).obj H) _⦋0⦌ ↦ R v.down) : SSet.{u + 2}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val, fun i ↦ x.down.property i⟩
      invFun := fun y ↦ ULift.up ⟨y.val.down, fun i ↦ y.property i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

private def uliftVertexSpannedIsoOfEquiv {H : SSet.{u + 1}} {H' : SSet.{u + 2}}
    (e : (SSet.uliftFunctor.{u + 2, u + 1}).obj H ≅ H')
    (R : H _⦋0⦌ → Prop) (R' : H' _⦋0⦌ → Prop)
    (hR : ∀ v : H _⦋0⦌, R' (e.hom.app (op ⦋0⦌) (ULift.up v)) ↔ R v) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (vertexSpannedSubcomplex R : SSet.{u + 1}) ≅
      (vertexSpannedSubcomplex R' : SSet.{u + 2}) := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let A := vertexSpannedSubcomplex R
  let A' := vertexSpannedSubcomplex R'
  let AL := vertexSpannedSubcomplex (fun v : (L.obj H) _⦋0⦌ ↦ R v.down)
  let fwd : L.obj (A : SSet.{u + 1}) ⟶ (A' : SSet.{u + 2}) :=
    Subcomplex.lift (L.map A.ι ≫ e.hom) (by
      rw [range_le_vertexSpannedSubcomplex_iff]
      intro v
      change R' (e.hom.app (op ⦋0⦌) (ULift.up v.down.val))
      rw [hR]
      exact (mem_vertexSpannedSubcomplex_zero_iff R v.down.val).1 v.down.property)
  let bwd₀ : (A' : SSet.{u + 2}) ⟶ (AL : SSet.{u + 2}) :=
    Subcomplex.lift (A'.ι ≫ e.inv) (by
      rw [range_le_vertexSpannedSubcomplex_iff]
      intro w
      let u := (e.inv.app (op ⦋0⦌) w.val).down
      have hu : e.hom.app (op ⦋0⦌) (ULift.up u) = w.val := by
        have h1 : ULift.up u = e.inv.app (op ⦋0⦌) w.val := rfl
        rw [h1]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) w.val
      change R u
      rw [← hR u, hu]
      exact (mem_vertexSpannedSubcomplex_zero_iff R' w.val).1 w.property)
  let bwd : (A' : SSet.{u + 2}) ⟶ L.obj (A : SSet.{u + 1}) :=
    bwd₀ ≫ (uliftVertexSpannedSubcomplexIso R).inv
  have hIsoComp : (uliftVertexSpannedSubcomplexIso R).hom ≫ AL.ι = L.map A.ι := rfl
  refine ⟨fwd, bwd, ?_, ?_⟩
  · have hMono : Mono (L.map A.ι) := by rw [← hIsoComp]; exact mono_comp _ _
    apply (cancel_mono (L.map A.ι)).1
    have hInvComp : (uliftVertexSpannedSubcomplexIso R).inv ≫ L.map A.ι = AL.ι := by
      rw [← hIsoComp, Iso.inv_hom_id_assoc]
    calc (fwd ≫ bwd) ≫ L.map A.ι
        = fwd ≫ bwd₀ ≫ ((uliftVertexSpannedSubcomplexIso R).inv ≫ L.map A.ι) := by
          simp only [bwd, Category.assoc]
      _ = fwd ≫ bwd₀ ≫ AL.ι := by rw [hInvComp]
      _ = fwd ≫ A'.ι ≫ e.inv := by rw [Subcomplex.lift_ι]
      _ = (L.map A.ι ≫ e.hom) ≫ e.inv := by rw [← Category.assoc, Subcomplex.lift_ι]
      _ = 𝟙 _ ≫ L.map A.ι := by simp
  · apply (cancel_mono A'.ι).1
    have hInvComp : (uliftVertexSpannedSubcomplexIso R).inv ≫ L.map A.ι = AL.ι := by
      rw [← hIsoComp, Iso.inv_hom_id_assoc]
    have hFwd : fwd ≫ A'.ι = L.map A.ι ≫ e.hom := Subcomplex.lift_ι _ _
    calc (bwd ≫ fwd) ≫ A'.ι
        = bwd₀ ≫ (uliftVertexSpannedSubcomplexIso R).inv ≫ (fwd ≫ A'.ι) := by
          simp only [bwd, Category.assoc]
      _ = bwd₀ ≫ (uliftVertexSpannedSubcomplexIso R).inv ≫ (L.map A.ι ≫ e.hom) := by
          rw [hFwd]
      _ = bwd₀ ≫ AL.ι ≫ e.hom := by
          rw [← Category.assoc (uliftVertexSpannedSubcomplexIso R).inv, hInvComp]
      _ = (A'.ι ≫ e.inv) ≫ e.hom := by rw [← Category.assoc, Subcomplex.lift_ι]
      _ = 𝟙 _ ≫ A'.ι := by simp

private theorem uliftVertexSpannedIsoOfEquiv_hom_ι {H : SSet.{u + 1}} {H' : SSet.{u + 2}}
    (e : (SSet.uliftFunctor.{u + 2, u + 1}).obj H ≅ H')
    (R : H _⦋0⦌ → Prop) (R' : H' _⦋0⦌ → Prop)
    (hR : ∀ v : H _⦋0⦌, R' (e.hom.app (op ⦋0⦌) (ULift.up v)) ↔ R v) :
    (uliftVertexSpannedIsoOfEquiv e R R' hR).hom ≫ (vertexSpannedSubcomplex R').ι =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (vertexSpannedSubcomplex R).ι ≫ e.hom := by
  dsimp only [uliftVertexSpannedIsoOfEquiv]
  exact Subcomplex.lift_ι _ _

private def essSmallCatSubcomplexNerveIso :
    simplicialNerveFunctor.obj
        essSmallCatSubcomplex_isSimplicialSubcategoryData.{u}.simplicialSubcategory ≅
      (essSmallCatSubcomplex.{u} : SSet.{u + 2}) :=
  essSmallCatSubcomplex_isSimplicialSubcategoryData.{u}.simplicialSubcategoryNerveIso

private def catRexKappaNerveIso (κ : Cardinal.{u}) :
    simplicialNerveFunctor.obj
        (catRexKappa_isSimplicialSubcategoryData.{u, w} κ).simplicialSubcategory ≅
      (catRexKappa.{u, w} κ : SSet.{w + 1}) :=
  (catRexKappa_isSimplicialSubcategoryData.{u, w} κ).simplicialSubcategoryNerveIso

private def essSmallCatRexKappaNerveIso (κ : Cardinal.{u}) :
    simplicialNerveFunctor.obj
        (essSmallCatRexKappa_isSimplicialSubcategoryData.{u} κ).simplicialSubcategory ≅
      (essSmallCatRexKappa.{u} κ : SSet.{u + 2}) :=
  (essSmallCatRexKappa_isSimplicialSubcategoryData.{u} κ).simplicialSubcategoryNerveIso

private def uliftCatToEssSmallSubcomplexObj
    (x : coherentYonedaLift catInfinitySimplicial.{u}) :
    essSmallCatSubcomplex_isSimplicialSubcategoryData.{u}.simplicialSubcategory :=
  ⟨uliftSmallQuasicategory x.down,
    (isEssentiallySmallQuasicategory_iff_exists_ulift _).2
      ⟨x.down, 𝟙 _, .of_categoricalEquivalences _ (categoricalEquivalences.id_mem _)⟩⟩

private def uliftCatToEssSmallSubcomplexHomIso
    (x y : coherentYonedaLift catInfinitySimplicial.{u}) :
    (x ⟶[SSet.{u + 2}] y) ≅
      (uliftCatToEssSmallSubcomplexObj x ⟶[SSet.{u + 2}] uliftCatToEssSmallSubcomplexObj y) where
  hom := Subcomplex.lift (uliftCatHomIso x.down y.down).hom (by
    change Subcomplex.range (uliftCatHomIso x.down y.down).hom ≤ vertexSpannedSubcomplex _
    rw [range_le_vertexSpannedSubcomplex_iff]; intro _; trivial)
  inv := (vertexSpannedSubcomplex _).ι ≫ (uliftCatHomIso x.down y.down).inv
  hom_inv_id := by
    rw [← Category.assoc, Subcomplex.lift_ι, Iso.hom_inv_id]
  inv_hom_id := by
    apply (cancel_mono (vertexSpannedSubcomplex _).ι).1
    rw [Category.assoc, Category.assoc, Subcomplex.lift_ι, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]

private theorem uliftCatToEssSmallSubcomplexHomIso_hom_ι
    (a b : coherentYonedaLift catInfinitySimplicial.{u}) :
    (uliftCatToEssSmallSubcomplexHomIso a b).hom ≫
        essSmallCatSubcomplex_isSimplicialSubcategoryData.{u}.simplicialSubcategoryInclusion.map
          (uliftCatToEssSmallSubcomplexObj a) (uliftCatToEssSmallSubcomplexObj b) =
      (uliftCatHomIso a.down b.down).hom := by
  dsimp only [uliftCatToEssSmallSubcomplexHomIso,
    IsSimplicialSubcategoryData.simplicialSubcategoryInclusion]
  exact Subcomplex.lift_ι _ _

private def uliftCatToEssSmallSubcomplexSimplicial :
    coherentYonedaLift catInfinitySimplicial.{u} ⟶
      essSmallCatSubcomplex_isSimplicialSubcategoryData.{u}.simplicialSubcategory where
  obj := uliftCatToEssSmallSubcomplexObj
  map x y := (uliftCatToEssSmallSubcomplexHomIso x y).hom
  map_id x := by
    let hData := essSmallCatSubcomplex_isSimplicialSubcategoryData.{u}
    apply (cancel_mono (hData.simplicialSubcategoryInclusion.map
      (uliftCatToEssSmallSubcomplexObj x) (uliftCatToEssSmallSubcomplexObj x))).1
    rw [Category.assoc, uliftCatToEssSmallSubcomplexHomIso_hom_ι x x,
      hData.simplicialSubcategoryInclusion.map_id (uliftCatToEssSmallSubcomplexObj x)]
    exact (uliftCatToLargeSimplicial.{u}.map_id x).trans rfl
  map_comp x y z := by
    let hData := essSmallCatSubcomplex_isSimplicialSubcategoryData.{u}
    apply (cancel_mono (hData.simplicialSubcategoryInclusion.map
      (uliftCatToEssSmallSubcomplexObj x) (uliftCatToEssSmallSubcomplexObj z))).1
    have hRhs : (((uliftCatToEssSmallSubcomplexHomIso x y).hom ⊗ₘ
        (uliftCatToEssSmallSubcomplexHomIso y z).hom) ≫
        eComp SSet.{u + 2} (uliftCatToEssSmallSubcomplexObj x)
          (uliftCatToEssSmallSubcomplexObj y) (uliftCatToEssSmallSubcomplexObj z)) ≫
        hData.simplicialSubcategoryInclusion.map
          (uliftCatToEssSmallSubcomplexObj x) (uliftCatToEssSmallSubcomplexObj z) =
        ((uliftCatHomIso x.down y.down).hom ⊗ₘ (uliftCatHomIso y.down z.down).hom) ≫
          eComp SSet.{u + 2} (uliftSmallQuasicategory x.down)
            (uliftSmallQuasicategory y.down) (uliftSmallQuasicategory z.down) := by
      rw [Category.assoc,
        hData.simplicialSubcategoryInclusion.map_comp
          (uliftCatToEssSmallSubcomplexObj x) (uliftCatToEssSmallSubcomplexObj y)
          (uliftCatToEssSmallSubcomplexObj z),
        MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        uliftCatToEssSmallSubcomplexHomIso_hom_ι x y,
        uliftCatToEssSmallSubcomplexHomIso_hom_ι y z]
      rfl
    rw [hRhs, Category.assoc, uliftCatToEssSmallSubcomplexHomIso_hom_ι x z]
    exact (uliftCatToLargeSimplicial.{u}.map_comp x y z).trans rfl

/-- The canonical categorical equivalence `(catInfinity.{u})↑ ⟶ essSmallCatSubcomplex.{u}` onto the
replete subcategory `Cat_∞ ⊆ \widehat{Cat}_∞` of essentially `u`-small `∞`-categories. -/
def uliftCatInfinityToEssSmallSubcomplex :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj catInfinity.{u} ⟶
      (essSmallCatSubcomplex.{u} : SSet.{u + 2}) :=
  (localUliftNerveIso catInfinitySimplicial.{u}).hom ≫
    simplicialNerveFunctor.map uliftCatToEssSmallSubcomplexSimplicial.{u} ≫
    essSmallCatSubcomplexNerveIso.{u}.hom

theorem uliftCatInfinityToEssSmallSubcomplex_comp_ι :
    uliftCatInfinityToEssSmallSubcomplex.{u} ≫ essSmallCatSubcomplex.{u}.ι =
      uliftCatInfinityToLarge.{u} := by
  change uliftCatInfinityToEssSmallSubcomplex.{u} ≫
      (nerveSubcategory (C := catInfinitySimplicial.{u + 1})
        (fun C ↦ IsEssentiallySmallQuasicategory.{u} C.1)
        (catInfinity.vertexPredicate fun _ _ _ ↦ True)).ι =
    uliftCatInfinityToLarge.{u}
  dsimp only [uliftCatInfinityToEssSmallSubcomplex, essSmallCatSubcomplexNerveIso,
    uliftCatInfinityToLarge]
  rw [Category.assoc, Category.assoc,
    essSmallCatSubcomplex_isSimplicialSubcategoryData.{u}.simplicialSubcategoryNerveIso_hom_ι,
    ← simplicialNerveFunctor.map_comp]
  congr 2

theorem categoricalEquivalences_uliftCatInfinityToEssSmallSubcomplex :
    SSet.categoricalEquivalences uliftCatInfinityToEssSmallSubcomplex.{u} := by
  let hData := essSmallCatSubcomplex_isSimplicialSubcategoryData.{u}
  let : (essSmallCatSubcomplex.{u} : SSet.{u + 2}).Quasicategory :=
    quasicategory_essSmallCatSubcomplex.{u}
  let : ∀ a b : coherentYonedaLift catInfinitySimplicial.{u}, (a ⟶[SSet.{u + 2}] b).KanComplex :=
    fun a b ↦ (kanComplex_ulift_iff _).2 (catInfinity.kanComplex_hom a.down b.down)
  let : ∀ a b : hData.simplicialSubcategory, (a ⟶[SSet.{u + 2}] b).KanComplex := fun a b ↦
    let : (a.1 ⟶[SSet.{u + 2}] b.1).KanComplex := catInfinity.kanComplex_hom a.1 b.1
    kanComplex_vertexSpannedSubcomplex_of_edge_iff fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  let : (simplicialNerveFunctor.obj (coherentYonedaLift catInfinitySimplicial.{u})).Quasicategory :=
    @SimplicialNerve.quasicategory
      (ForgetEnrichment SSet.{u + 2} (coherentYonedaLift catInfinitySimplicial.{u})) _ _
      (fun a b ↦ (kanComplex_ulift_iff _).2 (catInfinity.kanComplex_hom a.down b.down))
  let : (simplicialNerveFunctor.obj hData.simplicialSubcategory).Quasicategory :=
    quasicategory_of_iso_local essSmallCatSubcomplexNerveIso.{u}.symm
  have hFFSimp : SimplicialFunctor.IsFullyFaithful uliftCatToEssSmallSubcomplexSimplicial.{u} := by
    intro a b
    change IsIso (simplicialGeometricWeakEquivalences.Q.map
      (uliftCatToEssSmallSubcomplexHomIso a b).hom)
    exact Localization.inverts simplicialGeometricWeakEquivalences.Q
      simplicialGeometricWeakEquivalences _ (simplicialGeometricWeakEquivalences.of_isIso _)
  have hFFNerve : SimplicialMap.IsFullyFaithful
      (simplicialNerveFunctor.map uliftCatToEssSmallSubcomplexSimplicial.{u}) :=
    (SimplicialFunctor.isFullyFaithful_iff_coherentNerve _).1 hFFSimp
  have hEssNerve : SimplicialMap.IsEssentiallySurjective
      (simplicialNerveFunctor.map uliftCatToEssSmallSubcomplexSimplicial.{u}) := by
    refine ⟨fun Y₀ ↦ ?_⟩
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective Y₀
    let C : hData.simplicialSubcategory := coherentNerveVertexEquiv hData.simplicialSubcategory y
    obtain ⟨C₀, e, he⟩ := (isEssentiallySmallQuasicategory_iff_exists_ulift C.1.1).1 C.2
    let xObj : coherentYonedaLift catInfinitySimplicial.{u} := ULift.up C₀
    let x := (coherentNerveVertexEquiv (coherentYonedaLift catInfinitySimplicial.{u})).symm xObj
    obtain ⟨uV, vV, eSub, huV, hvV, hIsoSub⟩ :=
      isIso_homMk_catInfinitySubcategory_of_categoricalEquivalences.{u + 1}
        (P := fun D ↦ IsEssentiallySmallQuasicategory.{u} D.1)
        (R := fun _ _ _ ↦ True)
        (fun _ _ ↦ trivial) (fun _ _ _ _ _ _ _ ↦ trivial) (fun {_ _} _ _ {_ _} _ _ ↦ trivial)
        (fun {_ _} _ _ {_} _ ↦ trivial)
        (C := uliftSmallQuasicategory C₀) (D := C.1)
        ((isEssentiallySmallQuasicategory_iff_exists_ulift _).2
          ⟨C₀, 𝟙 _, .of_categoricalEquivalences _ (categoricalEquivalences.id_mem _)⟩)
        C.2 he.categoricalEquivalences
    let isoN := (SSet.mapHomotopyCategory essSmallCatSubcomplexNerveIso.{u}.inv).mapIso
      (@asIso _ _ _ _ (HomotopyCategory.homMk eSub) hIsoSub)
    have hMapX : essSmallCatSubcomplexNerveIso.{u}.inv.app (op ⦋0⦌) uV =
        (simplicialNerveFunctor.map uliftCatToEssSmallSubcomplexSimplicial.{u}).app (op ⦋0⦌) x := by
      apply (essSmallCatSubcomplexNerveIso.{u}.app (op ⦋0⦌)).toEquiv.injective
      change essSmallCatSubcomplexNerveIso.{u}.hom.app (op ⦋0⦌)
          (essSmallCatSubcomplexNerveIso.{u}.inv.app (op ⦋0⦌) uV) =
        essSmallCatSubcomplexNerveIso.{u}.hom.app (op ⦋0⦌) _
      have hL : essSmallCatSubcomplexNerveIso.{u}.hom.app (op ⦋0⦌)
          (essSmallCatSubcomplexNerveIso.{u}.inv.app (op ⦋0⦌) uV) = uV :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app essSmallCatSubcomplexNerveIso.{u}.inv_hom_id (op ⦋0⦌)) uV
      rw [hL]
      apply Subtype.ext
      rw [huV]
      have hN := ConcreteCategory.congr_hom
        (NatTrans.congr_app hData.simplicialSubcategoryNerveIso_hom_ι (op ⦋0⦌))
        ((simplicialNerveFunctor.map uliftCatToEssSmallSubcomplexSimplicial.{u}).app (op ⦋0⦌) x)
      refine Eq.symm (hN.trans ?_)
      apply catInfinity.vertexEquiv.injective
      rw [Equiv.apply_symm_apply]
      change coherentNerveVertexEquiv catInfinitySimplicial.{u + 1}
        ((simplicialNerveFunctor.map (uliftCatToEssSmallSubcomplexSimplicial.{u} ≫
          hData.simplicialSubcategoryInclusion)).app (op ⦋0⦌) x) = _
      rw [coherentNerveVertexEquiv_naturality]
      change uliftSmallQuasicategory
        (coherentNerveVertexEquiv (coherentYonedaLift catInfinitySimplicial.{u}) x).down = _
      rw [Equiv.apply_symm_apply]
    have hMapY : essSmallCatSubcomplexNerveIso.{u}.inv.app (op ⦋0⦌) vV = y := by
      apply (essSmallCatSubcomplexNerveIso.{u}.app (op ⦋0⦌)).toEquiv.injective
      change essSmallCatSubcomplexNerveIso.{u}.hom.app (op ⦋0⦌)
          (essSmallCatSubcomplexNerveIso.{u}.inv.app (op ⦋0⦌) vV) =
        essSmallCatSubcomplexNerveIso.{u}.hom.app (op ⦋0⦌) y
      have hL : essSmallCatSubcomplexNerveIso.{u}.hom.app (op ⦋0⦌)
          (essSmallCatSubcomplexNerveIso.{u}.inv.app (op ⦋0⦌) vV) = vV :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app essSmallCatSubcomplexNerveIso.{u}.inv_hom_id (op ⦋0⦌)) vV
      rw [hL]
      apply Subtype.ext
      rw [hvV]
      have hN := ConcreteCategory.congr_hom
        (NatTrans.congr_app hData.simplicialSubcategoryNerveIso_hom_ι (op ⦋0⦌)) y
      refine Eq.symm (hN.trans ?_)
      apply catInfinity.vertexEquiv.injective
      rw [Equiv.apply_symm_apply]
      change coherentNerveVertexEquiv catInfinitySimplicial.{u + 1}
        ((simplicialNerveFunctor.map hData.simplicialSubcategoryInclusion).app (op ⦋0⦌) y) = C.1
      rw [coherentNerveVertexEquiv_naturality]
      rfl
    exact ⟨HomotopyCategory.mk x,
      ⟨eqToIso (congrArg HomotopyCategory.mk hMapX.symm) ≪≫ isoN ≪≫
        eqToIso (congrArg HomotopyCategory.mk hMapY)⟩⟩
  have hCatNerve : SSet.categoricalEquivalences
      (simplicialNerveFunctor.map uliftCatToEssSmallSubcomplexSimplicial.{u}) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      ((SimplicialMap.isGeometricEquivalence_iff _).2 ⟨hFFNerve, hEssNerve⟩)
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso (localUliftNerveIso catInfinitySimplicial.{u}).hom)
    (categoricalEquivalences.comp_mem _ _ hCatNerve
      (categoricalEquivalences.of_isIso essSmallCatSubcomplexNerveIso.{u}.hom))

private def uliftCatRexKappaObj (κ : Cardinal.{u})
    (x : coherentYonedaLift (catRexKappa_isSimplicialSubcategoryData.{u, u} κ).simplicialSubcategory) :
    (essSmallCatRexKappa_isSimplicialSubcategoryData.{u} κ).simplicialSubcategory :=
  let _ : x.down.1.1.Quasicategory := x.down.1.2
  ⟨uliftSmallQuasicategory x.down.1,
    ⟨(hasKappaSmallColimits_ulift_iff x.down.1.1 κ).2 x.down.2,
      (isEssentiallySmallQuasicategory_iff_exists_ulift _).2
        ⟨x.down.1, 𝟙 _, .of_categoricalEquivalences _ (categoricalEquivalences.id_mem _)⟩⟩⟩

private def uliftCatRexKappaHomIso (κ : Cardinal.{u})
    (x y : coherentYonedaLift (catRexKappa_isSimplicialSubcategoryData.{u, u} κ).simplicialSubcategory) :
    (x ⟶[SSet.{u + 2}] y) ≅ (uliftCatRexKappaObj κ x ⟶[SSet.{u + 2}] uliftCatRexKappaObj κ y) := by
  let _ := x.down.1.2
  let _ := y.down.1.2
  refine uliftVertexSpannedIsoOfEquiv (uliftCatHomIso x.down.1 y.down.1) _ _ fun v ↦ ?_
  change PreservesKappaSmallColimits
      (catInfinity.homVertexEquiv (uliftSmallQuasicategory x.down.1)
        (uliftSmallQuasicategory y.down.1)
        ((uliftCatHomIso x.down.1 y.down.1).hom.app (op ⦋0⦌) (ULift.up v))) κ ↔
    PreservesKappaSmallColimits (catInfinity.homVertexEquiv x.down.1 y.down.1 v) κ
  erw [uliftCatHomIso_vertex x.down.1 y.down.1 v]
  exact preservesKappaSmallColimits_ulift_iff _ κ

private theorem uliftCatRexKappaHomIso_hom_ι (κ : Cardinal.{u})
    (x y : coherentYonedaLift
      (catRexKappa_isSimplicialSubcategoryData.{u, u} κ).simplicialSubcategory) :
    (uliftCatRexKappaHomIso κ x y).hom ≫
        (essSmallCatRexKappa_isSimplicialSubcategoryData.{u} κ).simplicialSubcategoryInclusion.map
          (uliftCatRexKappaObj κ x) (uliftCatRexKappaObj κ y) =
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        ((catRexKappa_isSimplicialSubcategoryData.{u, u} κ).simplicialSubcategoryInclusion.map
          x.down y.down) ≫
        (uliftCatHomIso x.down.1 y.down.1).hom := by
  dsimp only [uliftCatRexKappaHomIso, IsSimplicialSubcategoryData.simplicialSubcategoryInclusion]
  exact uliftVertexSpannedIsoOfEquiv_hom_ι _ _ _ _

private def uliftCatRexKappaSimplicial (κ : Cardinal.{u}) :
    coherentYonedaLift (catRexKappa_isSimplicialSubcategoryData.{u, u} κ).simplicialSubcategory ⟶
      (essSmallCatRexKappa_isSimplicialSubcategoryData.{u} κ).simplicialSubcategory where
  obj := uliftCatRexKappaObj κ
  map x y := (uliftCatRexKappaHomIso κ x y).hom
  map_id x := by
    let hS := catRexKappa_isSimplicialSubcategoryData.{u, u} κ
    let hL := essSmallCatRexKappa_isSimplicialSubcategoryData.{u} κ
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    apply (cancel_mono (hL.simplicialSubcategoryInclusion.map
      (uliftCatRexKappaObj κ x) (uliftCatRexKappaObj κ x))).1
    have hLift := uliftCatRexKappaHomIso_hom_ι κ x x
    have hRhs : eId SSet.{u + 2} (uliftCatRexKappaObj κ x) ≫
        hL.simplicialSubcategoryInclusion.map
          (uliftCatRexKappaObj κ x) (uliftCatRexKappaObj κ x) =
        eId SSet.{u + 2} (uliftSmallQuasicategory x.down.1) :=
      hL.simplicialSubcategoryInclusion.map_id (uliftCatRexKappaObj κ x)
    have hEId : eId SSet.{u + 2} x =
        Functor.LaxMonoidal.ε L ≫ L.map (eId SSet.{u + 1} x.down) := rfl
    rw [Category.assoc, hLift, hRhs, hEId, Category.assoc,
      ← CategoryTheory.Functor.map_comp_assoc,
      hS.simplicialSubcategoryInclusion.map_id x.down]
    exact uliftCatToLargeSimplicial.{u}.map_id (ULift.up x.down.1)
  map_comp x y z := by
    let hS := catRexKappa_isSimplicialSubcategoryData.{u, u} κ
    let hL := essSmallCatRexKappa_isSimplicialSubcategoryData.{u} κ
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    apply (cancel_mono (hL.simplicialSubcategoryInclusion.map
      (uliftCatRexKappaObj κ x) (uliftCatRexKappaObj κ z))).1
    have hRhs : (((uliftCatRexKappaHomIso κ x y).hom ⊗ₘ
        (uliftCatRexKappaHomIso κ y z).hom) ≫
        eComp SSet.{u + 2} (uliftCatRexKappaObj κ x) (uliftCatRexKappaObj κ y)
          (uliftCatRexKappaObj κ z)) ≫
        hL.simplicialSubcategoryInclusion.map
          (uliftCatRexKappaObj κ x) (uliftCatRexKappaObj κ z) =
        (L.map (hS.simplicialSubcategoryInclusion.map x.down y.down) ⊗ₘ
          L.map (hS.simplicialSubcategoryInclusion.map y.down z.down)) ≫
        ((uliftCatHomIso x.down.1 y.down.1).hom ⊗ₘ (uliftCatHomIso y.down.1 z.down.1).hom) ≫
        eComp SSet.{u + 2} (uliftSmallQuasicategory x.down.1)
          (uliftSmallQuasicategory y.down.1) (uliftSmallQuasicategory z.down.1) := by
      rw [Category.assoc,
        hL.simplicialSubcategoryInclusion.map_comp
          (uliftCatRexKappaObj κ x) (uliftCatRexKappaObj κ y) (uliftCatRexKappaObj κ z),
        MonoidalCategory.tensorHom_comp_tensorHom_assoc,
        uliftCatRexKappaHomIso_hom_ι κ x y, uliftCatRexKappaHomIso_hom_ι κ y z,
        ← MonoidalCategory.tensorHom_comp_tensorHom_assoc]
      rfl
    have hEComp : eComp SSet.{u + 2} x y z =
        Functor.LaxMonoidal.μ L _ _ ≫ L.map (eComp SSet.{u + 1} x.down y.down z.down) := rfl
    have hμ := Functor.LaxMonoidal.μ_natural L
      (hS.simplicialSubcategoryInclusion.map x.down y.down)
      (hS.simplicialSubcategoryInclusion.map y.down z.down)
    have hBase := uliftCatToLargeSimplicial.{u}.map_comp
      (ULift.up x.down.1) (ULift.up y.down.1) (ULift.up z.down.1)
    rw [hRhs, Category.assoc, uliftCatRexKappaHomIso_hom_ι κ x z, hEComp, Category.assoc,
      ← CategoryTheory.Functor.map_comp_assoc,
      hS.simplicialSubcategoryInclusion.map_comp x.down y.down z.down,
      CategoryTheory.Functor.map_comp_assoc, ← Category.assoc (Functor.LaxMonoidal.μ L _ _),
      ← hμ, Category.assoc, ← Category.assoc (Functor.LaxMonoidal.μ L _ _)]
    exact congrArg (_ ≫ ·) hBase

/-- **HTT Notation 5.5.7.7 (comparison between small and replete `Cat_∞^{Rex(κ)}`).** The canonical
categorical equivalence from the universe lift of `catRexKappa.{u, u} κ` (in `catInfinity.{u}`) to
the replete intersection `essSmallCatRexKappa.{u} κ = largeCatRexKappa.{u} κ ⊓ essSmallCatSubcomplex.{u}`
inside `largeCatInfinity.{u}`. -/
def uliftCatRexKappaEquivalence (κ : Cardinal.{u}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (catRexKappa.{u, u} κ : SSet.{u + 1}) ⟶
      (essSmallCatRexKappa.{u} κ : SSet.{u + 2}) :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map (catRexKappaNerveIso.{u, u} κ).inv ≫
    (localUliftNerveIso
      (catRexKappa_isSimplicialSubcategoryData.{u, u} κ).simplicialSubcategory).hom ≫
    simplicialNerveFunctor.map (uliftCatRexKappaSimplicial.{u} κ) ≫
    (essSmallCatRexKappaNerveIso.{u} κ).hom

/-- `uliftCatRexKappaEquivalence κ` commutes strictly with the subcategory inclusions into
`catInfinity.{u}` and `largeCatInfinity.{u}` along `uliftCatInfinityToLarge`. -/
theorem uliftCatRexKappaEquivalence_comp_ι (κ : Cardinal.{u}) :
    uliftCatRexKappaEquivalence.{u} κ ≫ (essSmallCatRexKappa.{u} κ).ι =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (catRexKappa.{u, u} κ).ι ≫
        uliftCatInfinityToLarge.{u} := by
  let hS := catRexKappa_isSimplicialSubcategoryData.{u, u} κ
  let hL := essSmallCatRexKappa_isSimplicialSubcategoryData.{u} κ
  change uliftCatRexKappaEquivalence.{u} κ ≫
      (nerveSubcategory (C := catInfinitySimplicial.{u + 1})
        (fun C ↦ HasKappaSmallColimits C.1 κ ∧ IsEssentiallySmallQuasicategory.{u} C.1)
        (catInfinity.vertexPredicate fun _ _ F ↦ PreservesKappaSmallColimits F κ)).ι =
    (SSet.uliftFunctor.{u + 2, u + 1}).map
      (nerveSubcategory (C := catInfinitySimplicial.{u})
        (fun C ↦ HasKappaSmallColimits C.1 κ)
        (catInfinity.vertexPredicate fun _ _ F ↦ PreservesKappaSmallColimits F κ)).ι ≫
      uliftCatInfinityToLarge.{u}
  dsimp only [uliftCatRexKappaEquivalence, catRexKappaNerveIso, essSmallCatRexKappaNerveIso,
    uliftCatInfinityToLarge]
  rw [Category.assoc, Category.assoc, Category.assoc, hL.simplicialSubcategoryNerveIso_hom_ι,
    ← simplicialNerveFunctor.map_comp]
  have hSimp : uliftCatRexKappaSimplicial.{u} κ ≫ hL.simplicialSubcategoryInclusion =
      localLiftSimplicialMap hS.simplicialSubcategoryInclusion ≫ uliftCatToLargeSimplicial.{u} := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
    simp only [uliftCatRexKappaSimplicial, localLiftSimplicialMap, uliftCatToLargeSimplicial,
      eqToHom_refl, Category.comp_id]
    exact uliftCatRexKappaHomIso_hom_ι κ x y
  rw [hSimp, simplicialNerveFunctor.map_comp, ← Category.assoc (localUliftNerveIso _).hom,
    ← localUliftNerveIso_naturality hS.simplicialSubcategoryInclusion, ← Category.assoc,
    ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← hS.simplicialSubcategoryNerveIso_hom_ι, Iso.inv_hom_id_assoc, Category.assoc]

/-- `uliftCatRexKappaEquivalence κ` is a categorical equivalence of quasicategories. -/
theorem categoricalEquivalences_uliftCatRexKappaEquivalence (κ : Cardinal.{u}) :
    SSet.categoricalEquivalences (uliftCatRexKappaEquivalence.{u} κ) := by
  let hS := catRexKappa_isSimplicialSubcategoryData.{u, u} κ
  let hL := essSmallCatRexKappa_isSimplicialSubcategoryData.{u} κ
  let : (catRexKappa.{u, u} κ : SSet.{u + 1}).Quasicategory := quasicategory_catRexKappa.{u, u} κ
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj (simplicialNerveFunctor.obj hS.simplicialSubcategory)).Quasicategory :=
    (quasicategory_ulift_iff _).2 (quasicategory_of_iso_local (catRexKappaNerveIso.{u, u} κ).symm)
  let : (essSmallCatRexKappa.{u} κ : SSet.{u + 2}).Quasicategory :=
    quasicategory_essSmallCatRexKappa.{u} κ
  let : ∀ a b : hL.simplicialSubcategory, (a ⟶[SSet.{u + 2}] b).KanComplex := fun a b ↦
    let : (a.1 ⟶[SSet.{u + 2}] b.1).KanComplex := catInfinity.kanComplex_hom a.1 b.1
    let : b.1.1.Quasicategory := b.1.2
    kanComplex_vertexSpannedSubcomplex_of_edge_iff fun e ↦ by
      have h := areHomotopic_of_homObject_edge e
      exact ⟨fun hf ↦ (preservesKappaSmallColimits_iff_isColimitDiagram _ κ).2 fun _ hK q hq ↦
        (isColimitDiagram_iff_of_areHomotopic (h.comp_left q)).1
          ((preservesKappaSmallColimits_iff_isColimitDiagram _ κ).1 hf hK q hq),
        fun hg ↦ (preservesKappaSmallColimits_iff_isColimitDiagram _ κ).2 fun _ hK q hq ↦
        (isColimitDiagram_iff_of_areHomotopic (h.symm.comp_left q)).1
          ((preservesKappaSmallColimits_iff_isColimitDiagram _ κ).1 hg hK q hq)⟩
  let : ∀ a b : coherentYonedaLift hS.simplicialSubcategory, (a ⟶[SSet.{u + 2}] b).KanComplex :=
    fun a b ↦ kanComplex_of_iso_local (uliftCatRexKappaHomIso κ a b).symm
  let : (simplicialNerveFunctor.obj (coherentYonedaLift hS.simplicialSubcategory)).Quasicategory :=
    quasicategory_of_iso_local (localUliftNerveIso hS.simplicialSubcategory)
  let : (simplicialNerveFunctor.obj hL.simplicialSubcategory).Quasicategory :=
    quasicategory_of_iso_local (essSmallCatRexKappaNerveIso.{u} κ).symm
  have hFFSimp : SimplicialFunctor.IsFullyFaithful (uliftCatRexKappaSimplicial.{u} κ) := by
    intro a b
    change IsIso (simplicialGeometricWeakEquivalences.Q.map (uliftCatRexKappaHomIso κ a b).hom)
    exact Localization.inverts simplicialGeometricWeakEquivalences.Q
      simplicialGeometricWeakEquivalences _ (simplicialGeometricWeakEquivalences.of_isIso _)
  have hFFNerve : SimplicialMap.IsFullyFaithful
      (simplicialNerveFunctor.map (uliftCatRexKappaSimplicial.{u} κ)) :=
    (SimplicialFunctor.isFullyFaithful_iff_coherentNerve _).1 hFFSimp
  have hEssNerve : SimplicialMap.IsEssentiallySurjective
      (simplicialNerveFunctor.map (uliftCatRexKappaSimplicial.{u} κ)) := by
    refine ⟨fun Y₀ ↦ ?_⟩
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective Y₀
    let C : hL.simplicialSubcategory := coherentNerveVertexEquiv hL.simplicialSubcategory y
    obtain ⟨C₀, e, he⟩ := (isEssentiallySmallQuasicategory_iff_exists_ulift C.1.1).1 C.2.2
    let : C₀.1.Quasicategory := C₀.2
    let : C.1.1.Quasicategory := C.1.2
    let : (catInfinity.lift C₀).Quasicategory := (quasicategory_ulift_iff C₀.1).2 C₀.2
    obtain ⟨eInv, heInv₁, heInv₂⟩ :=
      (SSet.categoricalEquivalences_iff_exists_inverse e).1 he.categoricalEquivalences
    have heInvCat : SSet.categoricalEquivalences eInv :=
      (SSet.categoricalEquivalences_iff_exists_inverse eInv).2 ⟨e, heInv₂, heInv₁⟩
    have hC₀Lift : HasKappaSmallColimits (catInfinity.lift C₀) κ :=
      hasKappaSmallColimits_of_categoricalEquivalences_local heInvCat C.2.1
    have hC₀ : HasKappaSmallColimits C₀.1 κ := (hasKappaSmallColimits_ulift_iff C₀.1 κ).1 hC₀Lift
    let xObj : coherentYonedaLift hS.simplicialSubcategory := ULift.up ⟨C₀, hC₀⟩
    let x := (coherentNerveVertexEquiv (coherentYonedaLift hS.simplicialSubcategory)).symm xObj
    obtain ⟨uV, vV, eSub, huV, hvV, hIsoSub⟩ :=
      isIso_homMk_catInfinitySubcategory_of_categoricalEquivalences.{u + 1}
        (P := fun D ↦ HasKappaSmallColimits D.1 κ ∧ IsEssentiallySmallQuasicategory.{u} D.1)
        (R := fun _ _ F ↦ PreservesKappaSmallColimits F κ)
        (fun D hD ↦ catRexKappa_id κ D hD.1)
        (fun _ _ _ f g hf hg ↦ catRexKappa_comp κ f g hf hg)
        (fun {_ D} _ _ {f g} hfg hf ↦
          let : D.1.Quasicategory := D.2
          (preservesKappaSmallColimits_iff_isColimitDiagram g κ).2 fun _ hK q hq ↦
            (isColimitDiagram_iff_of_areHomotopic (hfg.comp_left q)).1
              ((preservesKappaSmallColimits_iff_isColimitDiagram f κ).1 hf hK q hq))
        (fun {A B} _ _ {_} hfCat ↦
          let : A.1.Quasicategory := A.2
          let : B.1.Quasicategory := B.2
          preservesKappaSmallColimits_of_categoricalEquivalences_local hfCat κ)
        (C := uliftSmallQuasicategory C₀) (D := C.1)
        ⟨hC₀Lift, (isEssentiallySmallQuasicategory_iff_exists_ulift _).2
          ⟨C₀, 𝟙 _, .of_categoricalEquivalences _ (categoricalEquivalences.id_mem _)⟩⟩
        C.2 he.categoricalEquivalences
    let isoN := (SSet.mapHomotopyCategory (essSmallCatRexKappaNerveIso.{u} κ).inv).mapIso
      (@asIso _ _ _ _ (HomotopyCategory.homMk eSub) hIsoSub)
    have hMapX : (essSmallCatRexKappaNerveIso.{u} κ).inv.app (op ⦋0⦌) uV =
        (simplicialNerveFunctor.map (uliftCatRexKappaSimplicial.{u} κ)).app (op ⦋0⦌) x := by
      apply ((essSmallCatRexKappaNerveIso.{u} κ).app (op ⦋0⦌)).toEquiv.injective
      change (essSmallCatRexKappaNerveIso.{u} κ).hom.app (op ⦋0⦌)
          ((essSmallCatRexKappaNerveIso.{u} κ).inv.app (op ⦋0⦌) uV) =
        (essSmallCatRexKappaNerveIso.{u} κ).hom.app (op ⦋0⦌) _
      have h1 : (essSmallCatRexKappaNerveIso.{u} κ).hom.app (op ⦋0⦌)
          ((essSmallCatRexKappaNerveIso.{u} κ).inv.app (op ⦋0⦌) uV) = uV :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (essSmallCatRexKappaNerveIso.{u} κ).inv_hom_id (op ⦋0⦌)) uV
      rw [h1]
      apply Subtype.ext
      rw [huV]
      have hN := ConcreteCategory.congr_hom
        (NatTrans.congr_app hL.simplicialSubcategoryNerveIso_hom_ι (op ⦋0⦌))
        ((simplicialNerveFunctor.map (uliftCatRexKappaSimplicial.{u} κ)).app (op ⦋0⦌) x)
      refine Eq.symm (hN.trans ?_)
      apply catInfinity.vertexEquiv.injective
      rw [Equiv.apply_symm_apply]
      change coherentNerveVertexEquiv catInfinitySimplicial.{u + 1}
        ((simplicialNerveFunctor.map (uliftCatRexKappaSimplicial.{u} κ ≫
          hL.simplicialSubcategoryInclusion)).app (op ⦋0⦌) x) = _
      rw [coherentNerveVertexEquiv_naturality]
      change uliftSmallQuasicategory
        (coherentNerveVertexEquiv (coherentYonedaLift hS.simplicialSubcategory) x).down.1 = _
      rw [Equiv.apply_symm_apply]
    have hMapY : (essSmallCatRexKappaNerveIso.{u} κ).inv.app (op ⦋0⦌) vV = y := by
      apply ((essSmallCatRexKappaNerveIso.{u} κ).app (op ⦋0⦌)).toEquiv.injective
      change (essSmallCatRexKappaNerveIso.{u} κ).hom.app (op ⦋0⦌)
          ((essSmallCatRexKappaNerveIso.{u} κ).inv.app (op ⦋0⦌) vV) =
        (essSmallCatRexKappaNerveIso.{u} κ).hom.app (op ⦋0⦌) y
      have h1 : (essSmallCatRexKappaNerveIso.{u} κ).hom.app (op ⦋0⦌)
          ((essSmallCatRexKappaNerveIso.{u} κ).inv.app (op ⦋0⦌) vV) = vV :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (essSmallCatRexKappaNerveIso.{u} κ).inv_hom_id (op ⦋0⦌)) vV
      rw [h1]
      apply Subtype.ext
      rw [hvV]
      have hN := ConcreteCategory.congr_hom
        (NatTrans.congr_app hL.simplicialSubcategoryNerveIso_hom_ι (op ⦋0⦌)) y
      refine Eq.symm (hN.trans ?_)
      apply catInfinity.vertexEquiv.injective
      rw [Equiv.apply_symm_apply]
      change coherentNerveVertexEquiv catInfinitySimplicial.{u + 1}
        ((simplicialNerveFunctor.map hL.simplicialSubcategoryInclusion).app (op ⦋0⦌) y) = C.1
      rw [coherentNerveVertexEquiv_naturality]
      rfl
    exact ⟨HomotopyCategory.mk x,
      ⟨eqToIso (congrArg HomotopyCategory.mk hMapX.symm) ≪≫ isoN ≪≫
        eqToIso (congrArg HomotopyCategory.mk hMapY)⟩⟩
  have hCatNerve : SSet.categoricalEquivalences
      (simplicialNerveFunctor.map (uliftCatRexKappaSimplicial.{u} κ)) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
      ((SimplicialMap.isGeometricEquivalence_iff _).2 ⟨hFFNerve, hEssNerve⟩)
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso
      ((SSet.uliftFunctor.{u + 2, u + 1}).mapIso (catRexKappaNerveIso.{u, u} κ).symm).hom)
    (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso (localUliftNerveIso hS.simplicialSubcategory).hom)
      (categoricalEquivalences.comp_mem _ _ hCatNerve
        (categoricalEquivalences.of_isIso (essSmallCatRexKappaNerveIso.{u} κ).hom)))

end Section2RexEquivalence

/-! ### Section 3: Adjoint correspondence via HTT Proposition 5.5.7.2 and Corollary 5.5.2.9 -/

private theorem preservesSmallLimits_iff_preservesSmallLimitDiagrams {B C : SSet.{v}}
    (f : B ⟶ C) : PreservesSmallLimits.{u, v} f ↔ PreservesSmallLimitDiagrams.{u, v} f :=
  ⟨fun h {K} _ q hq ↦ @h K inferInstance q hq, fun h {K} _ q hq ↦ @h K inferInstance q hq⟩

private theorem preservesSmallLimitDiagrams_iff_of_areEquivalentFunctors
    {B C B' C' : SSet.{v}} [B.Quasicategory] [C.Quasicategory] [B'.Quasicategory] [C'.Quasicategory]
    {f : B ⟶ C} {f' : B' ⟶ C'} (h : AreEquivalentFunctors f f') :
    PreservesSmallLimitDiagrams.{u, v} f ↔ PreservesSmallLimitDiagrams.{u, v} f' :=
  (preservesSmallLimits_iff_preservesSmallLimitDiagrams f).symm.trans
    ((h.preservesSmallLimits_iff.{u}).trans
      (preservesSmallLimits_iff_preservesSmallLimitDiagrams f'))

/-- **HTT Notation 5.5.7.7 / Proposition 5.5.7.2 (adjoint edge correspondence).** Given an
adjunction `F : C.1 ⟶ D.1 ⊣ G : D.1 ⟶ C.1`, `F` defines an edge of `prLKappa.{u, v} κ` if and only
if `G` defines an edge of `prRKappa.{u, v} κ`. -/
theorem IsQuasicategoryLeftAdjoint.mem_prLKappa_iff_mem_prRKappa
    {C D : SmallQuasicategory.{max u v}} {F : C.1 ⟶ D.1} {G : D.1 ⟶ C.1}
    (hAdj : IsQuasicategoryLeftAdjoint F G) (κ : Cardinal.{u}) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm F).val ∈
        (prLKappa.{u, v} κ).obj (Opposite.op ⦋1⦌) ↔
      SSet.yonedaEquiv ((catInfinity.edgeEquiv D C).symm G).val ∈
        (prRKappa.{u, v} κ).obj (Opposite.op ⦋1⦌) := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  rw [mem_prLKappa_edgeEquiv_symm_iff, mem_prRKappa_edgeEquiv_symm_iff]
  constructor
  · rintro ⟨hC, hD, -, hComp⟩
    exact ⟨hD, hC,
      (hAdj.isSmallKappaContinuous_iff_preserves_isKappaCompactObject hC.2 hD.2.1).2 hComp,
      (preservesSmallLimits_iff_preservesSmallLimitDiagrams G).1
        (PreservesSmallLimits.of_isQuasicategoryLeftAdjoint hAdj)⟩
  · rintro ⟨hD, hC, hCont, -⟩
    exact ⟨hC, hD, preservesSmallColimits_of_isQuasicategoryLeftAdjoint hAdj,
      (hAdj.isSmallKappaContinuous_iff_preserves_isKappaCompactObject hC.2 hD.2.1).1 hCont⟩

/-- Combining HTT Corollary 5.5.2.9(1) with Proposition 5.5.7.2: a functor `F : C.1 ⟶ D.1` defines
an edge of `prLKappa.{u, max (u + 1) w} κ` if and only if it admits a right adjoint `G` defining an
edge of `prRKappa.{u, max (u + 1) w} κ`. -/
theorem mem_prLKappa_iff_exists_rightAdjoint_mem_prRKappa (κ : Cardinal.{u})
    {C D : SmallQuasicategory.{max (u + 1) w}} (F : C.1 ⟶ D.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm F).val ∈
        (prLKappa.{u, max (u + 1) w} κ).obj (op ⦋1⦌) ↔
      ∃ G : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G ∧
        SSet.yonedaEquiv ((catInfinity.edgeEquiv D C).symm G).val ∈
          (prRKappa.{u, max (u + 1) w} κ).obj (op ⦋1⦌) := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  constructor
  · intro hF
    have hFT := (mem_prLKappa_edgeEquiv_symm_iff.{u, max (u + 1) w} κ F).1 hF
    obtain ⟨G, hAdj⟩ :=
      (PresentableAdjointFunctor.exists_rightAdjoint_iff_preservesSmallColimits_inAmbient
        F hFT.1.1 hFT.2.1.1).2 hFT.2.2.1
    exact ⟨G, hAdj,
      (IsQuasicategoryLeftAdjoint.mem_prLKappa_iff_mem_prRKappa.{u, max (u + 1) w} hAdj κ).1 hF⟩
  · rintro ⟨G, hAdj, hG⟩
    exact (IsQuasicategoryLeftAdjoint.mem_prLKappa_iff_mem_prRKappa.{u, max (u + 1) w} hAdj κ).2 hG

/-- Large specialization of `mem_prLKappa_iff_exists_rightAdjoint_mem_prRKappa` (`Pr^L_κ` and
`Pr^R_κ` in `largeCatInfinity.{u}`). -/
theorem mem_largePrLKappa_iff_exists_rightAdjoint_mem_largePrRKappa (κ : Cardinal.{u})
    {C D : SmallQuasicategory.{u + 1}} (F : C.1 ⟶ D.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm F).val ∈ (largePrLKappa.{u} κ).obj (op ⦋1⦌) ↔
      ∃ G : D.1 ⟶ C.1, IsQuasicategoryLeftAdjoint F G ∧
        SSet.yonedaEquiv ((catInfinity.edgeEquiv D C).symm G).val ∈
          (largePrRKappa.{u} κ).obj (op ⦋1⦌) :=
  mem_prLKappa_iff_exists_rightAdjoint_mem_prRKappa.{u, u + 1} κ F

/-- Combining HTT Corollary 5.5.2.9(2) with Proposition 5.5.7.2: a functor `G : D.1 ⟶ C.1` defines
an edge of `prRKappa.{u, max (u + 1) w} κ` if and only if it admits a left adjoint `F` defining an
edge of `prLKappa.{u, max (u + 1) w} κ`. -/
theorem mem_prRKappa_iff_exists_leftAdjoint_mem_prLKappa (κ : Cardinal.{u})
    {C D : SmallQuasicategory.{max (u + 1) w}} (G : D.1 ⟶ C.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv D C).symm G).val ∈
        (prRKappa.{u, max (u + 1) w} κ).obj (op ⦋1⦌) ↔
      ∃ F : C.1 ⟶ D.1, IsQuasicategoryLeftAdjoint F G ∧
        SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm F).val ∈
          (prLKappa.{u, max (u + 1) w} κ).obj (op ⦋1⦌) := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  constructor
  · intro hG
    have hGT := (mem_prRKappa_edgeEquiv_symm_iff.{u, max (u + 1) w} κ G).1 hG
    obtain ⟨F, hAdj⟩ :=
      (PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient
        G hGT.1.1 hGT.2.1.1).2
        ⟨⟨κ, hGT.2.2.1⟩, (preservesSmallLimits_iff_preservesSmallLimitDiagrams G).2 hGT.2.2.2⟩
    exact ⟨F, hAdj,
      (IsQuasicategoryLeftAdjoint.mem_prLKappa_iff_mem_prRKappa.{u, max (u + 1) w} hAdj κ).2 hG⟩
  · rintro ⟨F, hAdj, hF⟩
    exact (IsQuasicategoryLeftAdjoint.mem_prLKappa_iff_mem_prRKappa.{u, max (u + 1) w} hAdj κ).1 hF

/-- Large specialization of `mem_prRKappa_iff_exists_leftAdjoint_mem_prLKappa` (`Pr^R_κ` and
`Pr^L_κ` in `largeCatInfinity.{u}`). -/
theorem mem_largePrRKappa_iff_exists_leftAdjoint_mem_largePrLKappa (κ : Cardinal.{u})
    {C D : SmallQuasicategory.{u + 1}} (G : D.1 ⟶ C.1) :
    SSet.yonedaEquiv ((catInfinity.edgeEquiv D C).symm G).val ∈ (largePrRKappa.{u} κ).obj (op ⦋1⦌) ↔
      ∃ F : C.1 ⟶ D.1, IsQuasicategoryLeftAdjoint F G ∧
        SSet.yonedaEquiv ((catInfinity.edgeEquiv C D).symm F).val ∈
          (largePrLKappa.{u} κ).obj (op ⦋1⦌) :=
  mem_prRKappa_iff_exists_leftAdjoint_mem_prLKappa.{u, u + 1} κ G

/-! ### Section 4: Equivalence `Pr^L ≃ (Pr^R)^op` and restriction `Pr^L_κ ≃ (Pr^R_κ)^op` -/

private theorem exists_catInfinityEdgeOf_any
    (e : (Δ[1] : SSet.{w + 1}) ⟶ catInfinity.{w}) :
    ∃ (C D : SmallQuasicategory.{w}) (F : C.1 ⟶ D.1), e = catInfinityEdgeOf F :=
  ⟨_, _, exists_eq_catInfinityEdgeOf e rfl rfl⟩

private theorem areEquivalentFunctors_uliftFunctor_map {A B A' B' : SSet.{v}} [B'.Quasicategory]
    {f : A ⟶ B} {f' : A' ⟶ B'} (h : AreEquivalentFunctors f f') :
    AreEquivalentFunctors ((SSet.uliftFunctor.{v + 1, v}).map f)
      ((SSet.uliftFunctor.{v + 1, v}).map f') := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  have habH : AreHomotopic (f ≫ b) (a ≫ f') := hab
  refine ⟨(SSet.uliftFunctor.{v + 1, v}).map a, (SSet.uliftFunctor.{v + 1, v}).map b,
    categoricalEquivalences_uliftFunctor_map ha, categoricalEquivalences_uliftFunctor_map hb, ?_⟩
  simpa only [Functor.map_comp] using habH.uliftFunctor_map

private theorem areEquivalentFunctors_rightAdjoint {A B A' B' : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [A'.Quasicategory] [B'.Quasicategory]
    {f : A ⟶ B} {g : B ⟶ A} {f' : A' ⟶ B'} {g' : B' ⟶ A'}
    (h : IsQuasicategoryLeftAdjoint f g) (h' : IsQuasicategoryLeftAdjoint f' g')
    (hf : AreEquivalentFunctors f f') : AreEquivalentFunctors g g' := by
  obtain ⟨a, b, ha, hb, hab⟩ := hf
  obtain ⟨a', ha₁, ha₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse a).1 ha
  have ha' : SSet.categoricalEquivalences a' :=
    (SSet.categoricalEquivalences_iff_exists_inverse a').2 ⟨a, ha₂, ha₁⟩
  have ha₁H : AreHomotopic (a ≫ a') (𝟙 A) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ha₁
  have hAdjTrans : IsQuasicategoryLeftAdjoint f (b ≫ g' ≫ a') :=
    h'.of_categoricalEquivalences ha hb hab (by
      have h1 : AreHomotopic ((b ≫ g' ≫ a') ≫ a) ((b ≫ g') ≫ (a' ≫ a)) := by
        simp only [Category.assoc]; exact .refl _
      have h2 : AreHomotopic ((b ≫ g') ≫ (a' ≫ a)) (b ≫ g') := by
        simpa only [Category.assoc, Category.comp_id] using
          ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ha₂).comp_left (b ≫ g')
      exact h1.trans h2)
  have hHom : AreHomotopic g (b ≫ g' ≫ a') := h.areHomotopic_rightAdjoint hAdjTrans
  refine ⟨b, a, hb, ha, ?_⟩
  have h1 := hHom.comp_right a
  have h2 : AreHomotopic ((b ≫ g' ≫ a') ≫ a) (b ≫ g') := by
    have h2' := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ha₂).comp_left (b ≫ g')
    simpa only [Category.assoc, Category.comp_id] using h2'
  exact h1.trans h2

private theorem areEquivalentFunctors_leftAdjoint {A B A' B' : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [A'.Quasicategory] [B'.Quasicategory]
    {f : A ⟶ B} {g : B ⟶ A} {f' : A' ⟶ B'} {g' : B' ⟶ A'}
    (h : IsQuasicategoryLeftAdjoint f g) (h' : IsQuasicategoryLeftAdjoint f' g')
    (hg : AreEquivalentFunctors g g') : AreEquivalentFunctors f f' := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  let : A'.op.Quasicategory := quasicategory_op
  let : B'.op.Quasicategory := quasicategory_op
  exact .of_op (areEquivalentFunctors_rightAdjoint h.op h'.op hg.op)

private theorem cartesianFibrationsEquivalent_op_of_bicartesian {X Y S : SSet.{v}}
    {p : X ⟶ S} {q : Y ⟶ S}
    (hpCocart : IsCocartesianFibration p)
    (hqCocart : IsCocartesianFibration q)
    (h : CartesianFibrationsEquivalent p q) :
    CartesianFibrationsEquivalent (opFunctor.map p) (opFunctor.map q) := by
  obtain ⟨f, hfOver, -, hfCat⟩ := h
  have hfOpOver : opFunctor.map f ≫ opFunctor.map q = opFunctor.map p := by
    rw [← Functor.map_comp, hfOver]
  have hfOpCat : SimplicialMap.IsCategoricalEquivalence (opFunctor.map f) :=
    .of_categoricalEquivalences _ ((categoricalEquivalences_op_iff f).2 hfCat.categoricalEquivalences)
  refine ⟨opFunctor.map f, hfOpOver, fun e he ↦ ?_, hfOpCat⟩
  exact (CartesianIntervalCorrespondence.isCartesianEdge_iff_of_equivalence_over
    (opFunctor.map f) (opFunctor.map q)
    hqCocart.categoricalFibrations_of_arbitrary_base
    (hfOpOver.symm ▸ hpCocart.categoricalFibrations_of_arbitrary_base)
    hfOpCat.categoricalEquivalences e).1 (hfOpOver.symm ▸ he)

private theorem cartesianFibrationsEquivalent_of_op_of_bicartesian {X Y S : SSet.{v}}
    {p : X ⟶ S} {q : Y ⟶ S}
    (hpCart : IsCartesianFibration p) (_hpCocart : IsCocartesianFibration p)
    (hqCart : IsCartesianFibration q) (_hqCocart : IsCocartesianFibration q)
    (h : CartesianFibrationsEquivalent (opFunctor.map p) (opFunctor.map q)) :
    CartesianFibrationsEquivalent p q := by
  have hpOpCocart : IsCocartesianFibration (opFunctor.map p) := by
    change IsCartesianFibration (opFunctor.map (opFunctor.map p))
    have hNat : opFunctor.map (opFunctor.map p) =
        (opFunctorCompOpFunctorIso.app X).hom ≫ p ≫ (opFunctorCompOpFunctorIso.app S).inv := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [hNat]
    exact isCartesianFibration_comp (isCartesianFibration_of_isIso _)
      (isCartesianFibration_comp hpCart (isCartesianFibration_of_isIso _))
  have hqOpCocart : IsCocartesianFibration (opFunctor.map q) := by
    change IsCartesianFibration (opFunctor.map (opFunctor.map q))
    have hNat : opFunctor.map (opFunctor.map q) =
        (opFunctorCompOpFunctorIso.app Y).hom ≫ q ≫ (opFunctorCompOpFunctorIso.app S).inv := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [hNat]
    exact isCartesianFibration_comp (isCartesianFibration_of_isIso _)
      (isCartesianFibration_comp hqCart (isCartesianFibration_of_isIso _))
  obtain ⟨g, hgOver, -, hgCat⟩ :=
    cartesianFibrationsEquivalent_op_of_bicartesian hpOpCocart hqOpCocart h
  let f : X ⟶ Y :=
    (opFunctorCompOpFunctorIso.app X).inv ≫ g ≫ (opFunctorCompOpFunctorIso.app Y).hom
  have hfOver : f ≫ q = p := by
    dsimp only [f]
    have hq : (opFunctorCompOpFunctorIso.app Y).hom ≫ q =
        opFunctor.map (opFunctor.map q) ≫ (opFunctorCompOpFunctorIso.app S).hom := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [Category.assoc, Category.assoc, hq, ← Category.assoc g, hgOver]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  have hfCat : SimplicialMap.IsCategoricalEquivalence f :=
    .of_categoricalEquivalences _
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences.comp_mem _ _ hgCat.categoricalEquivalences
          (categoricalEquivalences.of_isIso _)))
  refine ⟨f, hfOver, fun e he ↦ ?_, hfCat⟩
  exact (CartesianIntervalCorrespondence.isCartesianEdge_iff_of_equivalence_over f q
    hqCart.categoricalFibrations_of_arbitrary_base
    (hfOver.symm ▸ hpCart.categoricalFibrations_of_arbitrary_base)
    hfCat.categoricalEquivalences e).1 (hfOver.symm ▸ he)

/-- Pullback stability of `ClassifiesLargeCartesianFibration`. -/
theorem ClassifiesLargeCartesianFibration.pullback_snd {X S S' : SSet.{v + 1}}
    {p : X ⟶ S} {χ : S ⟶ ambientOppositeCatInfinity.{v}}
    (hχ : ClassifiesLargeCartesianFibration p χ) (f : S' ⟶ S) :
    ClassifiesLargeCartesianFibration (Limits.pullback.snd p f) (f ≫ χ) := by
  let qAmb := ambientUniversalProjection.{v}.hom
  refine ⟨isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p f) hχ.1, ?_⟩
  exact (hχ.2.pullback_snd hχ.1 (isCartesianFibration_ambientPullback χ) f).trans
    (.of_iso (pullbackLeftPullbackSndIso qAmb χ f) (pullbackLeftPullbackSndIso_hom_snd qAmb χ f))

/-- Edge pullback transport for `ClassifiesLargeCartesianFibration`: along any edge `e : Δ[1] ⟶ S`,
every associated right pullback functor `g` of `p` is equivalent to the universe lift of
`ambientOppositeEdgeFunctor (e ≫ χ)`. -/
theorem ClassifiesLargeCartesianFibration.areEquivalentFunctors_edgePullback
    {X S : SSet.{v + 1}} {p : X ⟶ S} {χ : S ⟶ ambientOppositeCatInfinity.{v}}
    (hχ : ClassifiesLargeCartesianFibration p χ) (e : (Δ[1] : SSet.{v + 1}) ⟶ S)
    {g : pullback p (edgeEndpointPoint e 1) ⟶ pullback p (edgeEndpointPoint e 0)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g) :
    AreEquivalentFunctors g
      ((SSet.uliftFunctor.{v + 1, v}).map (ambientOppositeEdgeFunctor (e ≫ χ))) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let qAmb := ambientUniversalProjection.{v}.hom
  obtain ⟨hp, f, hw, hfCart, hfCat⟩ := hχ
  have hqAmb : IsCartesianFibration qAmb := isCartesianFibration_ambientUniversalProjection.{v}
  have hqPb : IsCartesianFibration (pullback.snd qAmb χ) := isCartesianFibration_ambientPullback χ
  have hqEdge : IsCartesianFibration (pullback.snd qAmb (e ≫ χ)) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback qAmb (e ≫ χ)) hqAmb
  let : InnerFibration p := hp.innerFibration
  let : InnerFibration qAmb := hqAmb.innerFibration
  let : (pullback p (edgeEndpointPoint e 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p _)
  let : (pullback p (edgeEndpointPoint e 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p _)
  let : (pullback qAmb (edgeEndpointPoint (e ≫ χ) 1)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  let : (pullback qAmb (edgeEndpointPoint (e ≫ χ) 0)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd qAmb _)
  let C := ambientOppositeEdgeSource (e ≫ χ)
  let D := ambientOppositeEdgeTarget (e ≫ χ)
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let : (L.obj D.1).Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  let : (ambientMarkedValue (op C)).obj.Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let : (ambientMarkedValue (op D)).obj.Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  let MU := IntervalCorrespondence.ofEdge qAmb (e ≫ χ)
  obtain ⟨gUniv, hgUniv⟩ := MU.exists_isAssociatedRight hqEdge
  obtain ⟨u₁, u₀, hu₁, hu₀, hHomUniv⟩ :=
    ambientUniversalEdgePullback_areHomotopic (e ≫ χ) gUniv hgUniv
  have hUnivEq : AreEquivalentFunctors (L.map (ambientOppositeEdgeFunctor (e ≫ χ))) gUniv :=
    ⟨u₁, u₀, hu₁, hu₀, hHomUniv.symm⟩
  let pasteEdgePb := ((IsPullback.of_hasPullback (pullback.snd qAmb χ) e).flip.paste_vert
    (IsPullback.of_hasPullback qAmb χ).flip).flip
  let pasteEdge : pullback (pullback.snd qAmb χ) e ≅ pullback qAmb (e ≫ χ) :=
    pasteEdgePb.isoPullback
  let fEdge : pullback p e ⟶ pullback qAmb (e ≫ χ) :=
    baseChangeMap hw e ≫ pasteEdge.hom
  have hfEdge_snd : fEdge ≫ pullback.snd qAmb (e ≫ χ) = pullback.snd p e := by
    dsimp only [fEdge]
    rw [Category.assoc, pasteEdgePb.isoPullback_hom_snd]
    exact pullback.lift_snd _ _ _
  have hfEdge_fst : fEdge ≫ pullback.fst qAmb (e ≫ χ) =
      pullback.fst p e ≫ f ≫ pullback.fst qAmb χ := by
    dsimp only [fEdge]
    rw [Category.assoc, pasteEdgePb.isoPullback_hom_fst, ← Category.assoc]
    dsimp only [baseChangeMap]
    rw [pullback.lift_fst, Category.assoc]
  have hPtComp (i : Fin 2) : edgeEndpointPoint e i ≫ χ = edgeEndpointPoint (e ≫ χ) i := by
    rw [SSet.const_comp]; rfl
  let fFib (i : Fin 2) :
      pullback p (edgeEndpointPoint e i) ⟶ pullback qAmb (edgeEndpointPoint (e ≫ χ) i) :=
    baseChangeMap hw (edgeEndpointPoint e i) ≫
      (((IsPullback.of_hasPullback (pullback.snd qAmb χ) (edgeEndpointPoint e i)).flip.paste_vert
        (IsPullback.of_hasPullback qAmb χ).flip).flip.isoPullback).hom ≫
      eqToHom (congrArg (fun t ↦ pullback qAmb t) (hPtComp i))
  have hfFib_cat (i : Fin 2) : SSet.categoricalEquivalences (fFib i) := by
    have hAll : ∀ t : (Δ[0] : SSet.{v + 1}) ⟶ S,
        SimplicialMap.IsCategoricalEquivalence (baseChangeMap hw t) :=
      ((cartesianFibrationEquivalence_tfae hp hqPb f hw hfCart).out 1 2).1 hfCat
    exact SSet.categoricalEquivalences.comp_mem _ _
      (hAll (edgeEndpointPoint e i)).categoricalEquivalences
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso _)
        (SSet.categoricalEquivalences.of_isIso _))
  have hfFib_incl (i : Fin 2) :
      ((SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
          pullback.fst (pullback.snd p e) (SSet.const (stdSimplex.obj₀Equiv.symm i))) ≫ fEdge =
        fFib i ≫ ((SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e ≫ χ) i).inv ≫
          pullback.fst (pullback.snd qAmb (e ≫ χ))
            (SSet.const (stdSimplex.obj₀Equiv.symm i))) := by
    apply pullback.hom_ext
    · have hL : ((SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
          pullback.fst (pullback.snd p e) _) ≫ pullback.fst p e =
          pullback.fst p (edgeEndpointPoint e i) := by
        rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
          Iso.inv_hom_id_assoc]
      have hR : ((SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e ≫ χ) i).inv ≫
          pullback.fst (pullback.snd qAmb (e ≫ χ)) _) ≫ pullback.fst qAmb (e ≫ χ) =
          pullback.fst qAmb (edgeEndpointPoint (e ≫ χ) i) := by
        let ei := SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e ≫ χ) i
        exact (Category.assoc ei.inv _ _).trans
          ((congrArg (ei.inv ≫ ·)
            (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst qAmb (e ≫ χ) i).symm).trans
            (ei.inv_hom_id_assoc _))
      have hEq : ∀ {t₁ t₂ : (Δ[0] : SSet.{v + 1}) ⟶ ambientOppositeCatInfinity.{v}} (h : t₁ = t₂),
          eqToHom (congrArg (fun t ↦ pullback qAmb t) h) ≫ pullback.fst qAmb t₂ =
            pullback.fst qAmb t₁ := by
        rintro _ _ rfl; exact Category.id_comp _
      have hPaste : (((IsPullback.of_hasPullback (pullback.snd qAmb χ)
          (edgeEndpointPoint e i)).flip.paste_vert
          (IsPullback.of_hasPullback qAmb χ).flip).flip.isoPullback).hom ≫
          pullback.fst qAmb (edgeEndpointPoint e i ≫ χ) =
          pullback.fst (pullback.snd qAmb χ) (edgeEndpointPoint e i) ≫ pullback.fst qAmb χ :=
        IsPullback.isoPullback_hom_fst _
      calc
        (((SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
            pullback.fst (pullback.snd p e) _) ≫ fEdge) ≫ pullback.fst qAmb (e ≫ χ)
          = (((SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
              pullback.fst (pullback.snd p e) _) ≫ pullback.fst p e) ≫
              f ≫ pullback.fst qAmb χ :=
            (Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) hfEdge_fst).trans (Category.assoc _ _ _).symm)
        _ = pullback.fst p (edgeEndpointPoint e i) ≫ f ≫ pullback.fst qAmb χ := by rw [hL]
        _ = (baseChangeMap hw (edgeEndpointPoint e i) ≫
              pullback.fst (pullback.snd qAmb χ) (edgeEndpointPoint e i)) ≫
              pullback.fst qAmb χ := by
            dsimp only [baseChangeMap]; rw [pullback.lift_fst, Category.assoc]
        _ = baseChangeMap hw (edgeEndpointPoint e i) ≫
              ((((IsPullback.of_hasPullback (pullback.snd qAmb χ)
                (edgeEndpointPoint e i)).flip.paste_vert
                (IsPullback.of_hasPullback qAmb χ).flip).flip.isoPullback).hom ≫
                pullback.fst qAmb (edgeEndpointPoint e i ≫ χ)) := by
            rw [hPaste, Category.assoc]
        _ = fFib i ≫ pullback.fst qAmb (edgeEndpointPoint (e ≫ χ) i) := by
            dsimp only [fFib]; rw [Category.assoc, Category.assoc, hEq (hPtComp i)]
        _ = (fFib i ≫ ((SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e ≫ χ) i).inv ≫
              pullback.fst (pullback.snd qAmb (e ≫ χ)) _)) ≫ pullback.fst qAmb (e ≫ χ) :=
            (congrArg (fFib i ≫ ·) hR.symm).trans (Category.assoc _ _ _).symm
    · have hL : ((SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫
          pullback.fst (pullback.snd p e) _) ≫ pullback.snd p e =
          SSet.const (stdSimplex.obj₀Equiv.symm i) :=
        (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.condition (f := pullback.snd p e)
            (g := SSet.const (stdSimplex.obj₀Equiv.symm i)))).trans
            (by rw [← Category.assoc, SSet.comp_const]))
      have hR : ((SimplicialCorrespondence.edgeEndpointFiberIso qAmb (e ≫ χ) i).inv ≫
          pullback.fst (pullback.snd qAmb (e ≫ χ)) _) ≫ pullback.snd qAmb (e ≫ χ) =
          SSet.const (stdSimplex.obj₀Equiv.symm i) :=
        (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.condition (f := pullback.snd qAmb (e ≫ χ))
            (g := SSet.const (stdSimplex.obj₀Equiv.symm i)))).trans
            (by rw [← Category.assoc, SSet.comp_const]))
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) hfEdge_snd).trans
          (hL.trans ((SSet.comp_const _ _).symm.trans
            ((congrArg (fFib i ≫ ·) hR.symm).trans (Category.assoc _ _ _).symm))))
  have ht : SSet.categoricalEquivalences (fFib 1 ≫ MU.target) :=
    SSet.categoricalEquivalences.comp_mem _ _ (hfFib_cat 1) MU.targetEquivalence
  have hAssoc₂ : (MU.withTarget (fFib 1 ≫ MU.target) ht).IsAssociatedRight (fFib 1 ≫ gUniv) :=
    MU.isAssociatedRight_withTarget_comp (fFib 1) ht hgUniv
  obtain ⟨G, hG⟩ := hg
  let Ghom : pullback p (edgeEndpointPoint e 1) ⊗ (Δ[1] : SSet.{v + 1}) ⟶ pullback p e := G.hom
  have hAssoc₁ : (MU.withTarget (fFib 1 ≫ MU.target) ht).IsAssociatedRight (g ≫ fFib 0) := by
    refine ⟨⟨Ghom ≫ fEdge,
      (Category.assoc Ghom fEdge _).trans ((congrArg (Ghom ≫ ·) hfEdge_snd).trans G.over),
      (Category.assoc _ Ghom fEdge).symm.trans
        ((congrArg (· ≫ fEdge) G.atSource).trans
          ((Category.assoc g _ fEdge).trans (congrArg (g ≫ ·) (hfFib_incl 0)))),
      (Category.assoc _ Ghom fEdge).symm.trans
        ((congrArg (· ≫ fEdge) G.atTarget).trans (hfFib_incl 1))⟩,
      fun x ↦ ?_⟩
    have hxBase : IsCartesianEdge p
        ((IntervalCorrespondence.intervalEdge x ≫ Ghom) ≫ pullback.fst p e) :=
      (hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p e) _).1 (hG x)
    have hxF : IsCartesianEdge (pullback.snd qAmb χ)
        (((IntervalCorrespondence.intervalEdge x ≫ Ghom) ≫ pullback.fst p e) ≫ f) :=
      hfCart _ hxBase
    have hxAmb : IsCartesianEdge qAmb
        ((((IntervalCorrespondence.intervalEdge x ≫ Ghom) ≫ pullback.fst p e) ≫ f) ≫
          pullback.fst qAmb χ) :=
      (hqAmb.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback qAmb χ) _).1 hxF
    apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback qAmb (e ≫ χ))
    have hEqAmb : (IntervalCorrespondence.intervalEdge x ≫ Ghom ≫ fEdge) ≫
          pullback.fst qAmb (e ≫ χ) =
        (((IntervalCorrespondence.intervalEdge x ≫ Ghom) ≫ pullback.fst p e) ≫ f) ≫
          pullback.fst qAmb χ := by
      calc
        (IntervalCorrespondence.intervalEdge x ≫ Ghom ≫ fEdge) ≫ pullback.fst qAmb (e ≫ χ)
          = (IntervalCorrespondence.intervalEdge x ≫ Ghom) ≫
              (fEdge ≫ pullback.fst qAmb (e ≫ χ)) := by simp only [Category.assoc]
        _ = (IntervalCorrespondence.intervalEdge x ≫ Ghom) ≫
              (pullback.fst p e ≫ f ≫ pullback.fst qAmb χ) := by rw [hfEdge_fst]
        _ = _ := by simp only [Category.assoc]
    exact hEqAmb.symm ▸ hxAmb
  have hHom : AreHomotopic (g ≫ fFib 0) (fFib 1 ≫ gUniv) :=
    (MU.withTarget (fFib 1 ≫ MU.target) ht).areHomotopic_of_isAssociatedRight hqEdge hAssoc₁ hAssoc₂
  have hgEq : AreEquivalentFunctors g gUniv := ⟨fFib 1, fFib 0, hfFib_cat 1, hfFib_cat 0, hHom⟩
  exact .of_cospan hgEq hUnivEq

private abbrev localOppositeEdge {S : SSet.{w}} (e : (Δ[1] : SSet.{w}) ⟶ S) : Δ[1] ⟶ S.op :=
  (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e

private theorem localOppositeEdge_involutive {T : SSet.{w}} (e : (Δ[1] : SSet.{w}) ⟶ T) :
    localOppositeEdge (localOppositeEdge e) = e ≫ opFunctorCompOpFunctorIso.inv.app T := by
  have h : (stdSimplex.opIso.{w} ⦋1⦌).inv ≫ opFunctor.map (stdSimplex.opIso ⦋1⦌).inv =
      opFunctorCompOpFunctorIso.inv.app Δ[1] := by
    ext ⟨⟨n⟩⟩ x
    apply stdSimplex.ext
    intro i
    change ((x : Δ[1] _⦋n⦌) i.rev.rev).rev.rev = (x : Δ[1] _⦋n⦌) i
    rw [Fin.rev_rev, Fin.rev_rev]
  rw [localOppositeEdge, localOppositeEdge, Functor.map_comp, ← Category.assoc, h]
  exact (opFunctorCompOpFunctorIso.inv.naturality e).symm

private theorem localIntervalFace_naturality {K K' : SSet.{w}} (k : K ⟶ K') (i : Fin 2) :
    IntervalCorrespondence.intervalFace K i ≫ k ▷ (Δ[1] : SSet.{w}) =
      k ≫ IntervalCorrespondence.intervalFace K' i := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalFace]
  · simp [IntervalCorrespondence.intervalFace, SSet.comp_const]

private theorem localIntervalEdge_naturality {K K' : SSet.{w}} (k : K ⟶ K') (x : K _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ k ▷ (Δ[1] : SSet.{w}) =
      IntervalCorrespondence.intervalEdge (k.app (op ⦋0⦌) x) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
  · simp [IntervalCorrespondence.intervalEdge]

private theorem localExists_isAssociatedRight_of_iso {C D C' D' : SSet.{w}}
    (M : IntervalCorrespondence C D) (M' : IntervalCorrespondence C' D')
    [IsIso M.source] [IsIso M.target] [IsIso M'.source] [IsIso M'.target]
    (φ : M.total ≅ M'.total) (hφ : φ.hom ≫ M'.projection = M.projection) {g : D ⟶ C}
    (hg : M.IsAssociatedRight g) :
    ∃ (c : C ≅ C') (d : D ≅ D'), M'.IsAssociatedRight (d.inv ≫ g ≫ c.hom) := by
  have hφ' : φ.inv ≫ M.projection = M'.projection := by rw [Iso.inv_comp_eq, hφ]
  let fib (i : Fin 2) : correspondenceFiber M.projection i ≅ correspondenceFiber M'.projection i :=
    asIso (pullback.map _ _ _ _ φ.hom (𝟙 _) (𝟙 _) (by simp [hφ]) (by simp))
  have hfib (i : Fin 2) : (fib i).hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ φ.hom :=
    pullback.lift_fst _ _ _
  let c : C ≅ C' := asIso M.source ≪≫ fib 0 ≪≫ (asIso M'.source).symm
  let d : D ≅ D' := asIso M.target ≪≫ fib 1 ≪≫ (asIso M'.target).symm
  have hc : c.hom ≫ M'.sourceInclusion = M.sourceInclusion ≫ φ.hom := by simp [c, hfib]
  have hd : d.hom ≫ M'.targetInclusion = M.targetInclusion ≫ φ.hom := by simp [d, hfib]
  obtain ⟨G, hG⟩ := hg
  refine ⟨c, d, ⟨⟨d.inv ▷ _ ≫ G.hom ≫ φ.hom, ?_, ?_, ?_⟩, fun y ↦ ?_⟩⟩
  · rw [Category.assoc, Category.assoc, hφ, G.over, whiskerRight_snd]
  · rw [← Category.assoc, localIntervalFace_naturality, Category.assoc, ← Category.assoc _ G.hom,
      G.atSource]
    simp only [Category.assoc, hc]
  · rw [← Category.assoc, localIntervalFace_naturality, Category.assoc, ← Category.assoc _ G.hom,
      G.atTarget, ← hd, Iso.inv_hom_id_assoc]
  · rw [← Category.assoc, localIntervalEdge_naturality, ← Category.assoc]
    have pb : IsPullback φ.inv M'.projection M.projection (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hφ']⟩
    apply isCartesianEdge_of_isPullback pb
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact hG _

private theorem localExists_isAssociatedRight_op {X S : SSet.{w}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{w}) ⟶ S) {g : pullback p (edgeEndpointPoint e 0) ⟶
      pullback p (edgeEndpointPoint e 1)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g) :
    ∃ g' : pullback (opFunctor.map p) (edgeEndpointPoint (localOppositeEdge e) 1) ⟶
        pullback (opFunctor.map p) (edgeEndpointPoint (localOppositeEdge e) 0),
      (IntervalCorrespondence.ofEdge (opFunctor.map p) (localOppositeEdge e)).IsAssociatedRight g' ∧
        AreEquivalentFunctors g' (opFunctor.map g) := by
  let : opFunctor.{w}.IsEquivalence := opEquivalence.isEquivalence_functor
  let M := IntervalCorrespondence.ofEdge p e
  let M' := IntervalCorrespondence.ofEdge (opFunctor.map p) (localOppositeEdge e)
  let pb : IsPullback (opFunctor.map (pullback.fst p e))
      (opFunctor.map (pullback.snd p e) ≫ (stdSimplex.opIso ⦋1⦌).hom)
      (opFunctor.map p) (localOppositeEdge e) :=
    ((IsPullback.of_hasPullback p e).map opFunctor).of_iso
      (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋1⦌) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [localOppositeEdge])
  have : IsIso M.source := (SimplicialCorrespondence.edgeEndpointFiberIso p e 0).isIso_inv
  have : IsIso M.target := (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).isIso_inv
  have : IsIso M'.source := (SimplicialCorrespondence.edgeEndpointFiberIso _ _ 0).isIso_inv
  have : IsIso M'.target := (SimplicialCorrespondence.edgeEndpointFiberIso _ _ 1).isIso_inv
  have : IsIso M.opposite.source := IsIso.comp_isIso' (Functor.map_isIso opFunctor M.target)
    (IntervalCorrespondence.oppositeFiberIso M.projection 1).isIso_hom
  have : IsIso M.opposite.target := IsIso.comp_isIso' (Functor.map_isIso opFunctor M.source)
    (IntervalCorrespondence.oppositeFiberIso M.projection 0).isIso_hom
  obtain ⟨c, d, h⟩ := localExists_isAssociatedRight_of_iso M.opposite M' pb.isoPullback
    pb.isoPullback_hom_snd ((M.isAssociatedRight_opposite_iff g).2 hg)
  exact ⟨_, h, .of_iso d.symm c.symm (by simp)⟩

private theorem areHomotopic_of_op_local {T C : SSet.{w}} [C.Quasicategory] {f g : T ⟶ C}
    (h : AreHomotopic (opFunctor.map f) (opFunctor.map g)) : AreHomotopic f g := by
  let : C.op.Quasicategory := quasicategory_op
  have h' := (h.op.comp_left (opFunctorCompOpFunctorIso.inv.app T)).comp_right
    (opFunctorCompOpFunctorIso.hom.app C)
  have key (k : T ⟶ C) : (opFunctorCompOpFunctorIso.inv.app T ≫
      opFunctor.map (opFunctor.map k)) ≫ opFunctorCompOpFunctorIso.hom.app C = k := rfl
  rwa [key, key] at h'

namespace ClassifiesLargeCocartesianFibration

/-- Pullback stability of `ClassifiesLargeCocartesianFibration`. -/
theorem pullback_snd {X T T' : SSet.{v + 1}} {p : X ⟶ T} {χ : T ⟶ catInfinity.{v}}
    (hχ : ClassifiesLargeCocartesianFibration p χ) (f : T' ⟶ T) :
    ClassifiesLargeCocartesianFibration (Limits.pullback.snd p f) (f ≫ χ) := by
  let : opFunctor.{v + 1}.IsEquivalence := opEquivalence.isEquivalence_functor
  have hc' : IsCocartesianFibration (Limits.pullback.snd p f) :=
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback p f) ((isCocartesianFibration_iff_shared p).1 hχ.1))
  let pbOp := (IsPullback.of_hasPullback p f).map opFunctor
  have hPb : ClassifiesLargeCartesianFibration
      (Limits.pullback.snd (opFunctor.map p) (opFunctor.map f))
      (opFunctor.map f ≫ largeOppositeClassifier χ) :=
    hχ.2.pullback_snd (opFunctor.map f)
  have hEq : opFunctor.map f ≫ largeOppositeClassifier χ = largeOppositeClassifier (f ≫ χ) := by
    simp only [largeOppositeClassifier, Functor.map_comp, Category.assoc]
  rw [hEq] at hPb
  exact ⟨hc', hc', (CartesianFibrationsEquivalent.of_iso pbOp.isoPullback
    pbOp.isoPullback_hom_snd).trans hPb.2⟩

/-- Edge pushforward transport for `ClassifiesLargeCocartesianFibration`: along any edge
`e : Δ[1] ⟶ T` with `e ≫ χ = catInfinityEdgeOf F`, every associated left pushforward functor `g`
of `p` is equivalent to the universe lift of `F`. -/
theorem areEquivalentFunctors_edgePushforward {X T : SSet.{v + 1}} {p : X ⟶ T}
    {χ : T ⟶ catInfinity.{v}} (hχ : ClassifiesLargeCocartesianFibration p χ)
    (e : (Δ[1] : SSet.{v + 1}) ⟶ T)
    {g : pullback p (edgeEndpointPoint e 0) ⟶ pullback p (edgeEndpointPoint e 1)}
    (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g)
    {C D : SmallQuasicategory.{v}} {F : C.1 ⟶ D.1} (hF : e ≫ χ = catInfinityEdgeOf F) :
    AreEquivalentFunctors g ((SSet.uliftFunctor.{v + 1, v}).map F) := by
  let L := SSet.uliftFunctor.{v + 1, v}
  let := C.2
  let := D.2
  let hp : InnerFibration p := (isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hχ.1 |>.1
  let hp' : InnerFibration (opFunctor.map p) := hχ.2.1.innerFibration
  let (t : (Δ[0] : SSet.{v + 1}) ⟶ T) : (pullback p t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p t)
  let (t : (Δ[0] : SSet.{v + 1}) ⟶ T.op) : (pullback (opFunctor.map p) t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd _ t)
  let (A : SSet.{v}) [A.Quasicategory] : A.op.Quasicategory := quasicategory_op
  let (A : SSet.{v + 1}) [A.Quasicategory] : A.op.Quasicategory := quasicategory_op
  let (A : SSet.{v}) [A.Quasicategory] : (L.obj A).Quasicategory :=
    (quasicategory_ulift_iff A).2 inferInstance
  obtain ⟨g', hg', hgg'⟩ := localExists_isAssociatedRight_op p e hg
  obtain ⟨F', hF'⟩ := exists_eq_catInfinityEdgeOf ((e ≫ χ) ≫ catInfinityOpposite) rfl rfl
  have hFF' : AreEquivalentFunctors F' (opFunctor.map F) :=
    .of_opposite ((congrArg (· ≫ catInfinityOpposite) hF).symm.trans hF')
  let := (catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫
    (e ≫ χ) ≫ catInfinityOpposite))).2
  let := (catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
    (e ≫ χ) ≫ catInfinityOpposite))).2
  let E := localOppositeEdge e ≫ largeOppositeClassifier χ
  let := (ambientOppositeEdgeSource E).2
  let := (ambientOppositeEdgeTarget E).2
  have hEeq : E = (stdSimplex.opIso ⦋1⦌).inv ≫
      opFunctor.map (catInfinityEdgeOf F') ≫ catInfinity.oppositeIso.hom := by
    have hComp : e ≫ (χ ≫ catInfinityOpposite) = catInfinityEdgeOf F' :=
      (Category.assoc e χ catInfinityOpposite).symm.trans hF'
    dsimp only [E, localOppositeEdge, largeOppositeClassifier]
    rw [Category.assoc, ← Category.assoc (opFunctor.map e), ← Functor.map_comp]
    exact congrArg
      (fun k ↦ (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map k ≫ catInfinity.oppositeIso.hom) hComp
  have hE : AreEquivalentFunctors (ambientOppositeEdgeFunctor E) F' := by
    rw [hEeq]; exact areEquivalentFunctors_ambientOppositeEdgeFunctor F'
  have h₁ : AreEquivalentFunctors g' (L.map (ambientOppositeEdgeFunctor E)) :=
    hχ.2.areEquivalentFunctors_edgePullback (localOppositeEdge e) hg'
  have hOpEq : AreEquivalentFunctors (opFunctor.map g) (opFunctor.map (L.map F)) :=
    hgg'.symm.trans (h₁.trans ((areEquivalentFunctors_uliftFunctor_map hE).trans
      (areEquivalentFunctors_uliftFunctor_map hFF')))
  exact .of_op hOpEq

/-- Vertex-fiber equivalence for `ClassifiesLargeCocartesianFibration`: at every point `s : Δ[0] ⟶ T`,
`pullback p s` is categorically equivalent to the universe lift of `(catInfinity.vertexEquiv (s ≫ χ)).1`. -/
theorem exists_lifted_fiber_equivalence {X T : SSet.{v + 1}} {p : X ⟶ T}
    {χ : T ⟶ catInfinity.{v}} (hχ : ClassifiesLargeCocartesianFibration p χ)
    (s : (Δ[0] : SSet.{v + 1}) ⟶ T) :
    ∃ f : pullback p s ⟶
        (SSet.uliftFunctor.{v + 1, v}).obj
          (catInfinity.vertexEquiv (SSet.yonedaEquiv (s ≫ χ))).1,
      SSet.categoricalEquivalences f := by
  let hp : InnerFibration p := (isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hχ.1 |>.1
  let (t : (Δ[0] : SSet.{v + 1}) ⟶ T) : (pullback p t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p t)
  let x : T _⦋0⦌ := SSet.yonedaEquiv s
  have hs : s = SSet.const x := by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [hs]
  let e : (Δ[1] : SSet.{v + 1}) ⟶ T := SSet.const x
  obtain ⟨g, hg⟩ := (IntervalCorrespondence.ofEdge p e).exists_isAssociatedLeft
    ((isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback p e) ((isCocartesianFibration_iff_shared p).1 hχ.1)))
  let C := catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.const x ≫ χ))
  have he : e ≫ χ = SSet.const (SSet.yonedaEquiv (SSet.const x ≫ χ)) := by
    rw [SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
  have hC (i : Fin 2) : catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ i ≫ (e ≫ χ))) = C := by
    rw [he, SSet.comp_const, SSet.yonedaEquiv_const]
  obtain ⟨F, hF⟩ := exists_eq_catInfinityEdgeOf (e ≫ χ) (hC 1) (hC 0)
  obtain ⟨a, -, ha, -⟩ := hχ.areEquivalentFunctors_edgePushforward e hg hF
  have hEnd : edgeEndpointPoint e 0 = SSet.const x := by
    rw [edgeEndpointPoint_zero, SSet.comp_const]
  exact ⟨eqToHom (congrArg (fun t ↦ pullback p t) hEnd.symm) ≫ a,
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) ha⟩

end ClassifiesLargeCocartesianFibration

private abbrev universalLargeCocartesianTotal {T : SSet.{v + 1}} (χ : T ⟶ catInfinity.{v}) :
    SSet.{v + 1} :=
  (pullback ambientUniversalProjection.{v}.hom (largeOppositeClassifier χ)).op

private abbrev universalLargeCocartesianProjection {T : SSet.{v + 1}} (χ : T ⟶ catInfinity.{v}) :
    universalLargeCocartesianTotal χ ⟶ T :=
  opFunctor.map (pullback.snd ambientUniversalProjection.{v}.hom (largeOppositeClassifier χ)) ≫
    (opFunctorCompOpFunctorIso.app T).hom

private theorem classifiesLargeCocartesianFibration_universal {T : SSet.{v + 1}}
    (χ : T ⟶ catInfinity.{v}) :
    ClassifiesLargeCocartesianFibration (universalLargeCocartesianProjection χ) χ := by
  let q₀ := pullback.snd ambientUniversalProjection.{v}.hom (largeOppositeClassifier χ)
  have hq₀ : IsCartesianFibration q₀ := isCartesianFibration_ambientPullback _
  let iso : (universalLargeCocartesianTotal χ).op ≅
      pullback ambientUniversalProjection.{v}.hom (largeOppositeClassifier χ) :=
    opFunctorCompOpFunctorIso.app _
  have hComm : iso.hom ≫ q₀ = opFunctor.map (universalLargeCocartesianProjection χ) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  have hc : IsCocartesianFibration (universalLargeCocartesianProjection χ) := by
    change IsCartesianFibration (opFunctor.map (universalLargeCocartesianProjection χ))
    rw [← hComm]
    exact isCartesianFibration_comp (isCartesianFibration_of_isIso iso.hom) hq₀
  exact ⟨hc, hc, .of_iso iso hComm⟩

private theorem exists_areHomotopic_largeOppositeClassifier {T : SSet.{v + 1}}
    (χ' : T.op ⟶ ambientOppositeCatInfinity.{v}) :
    ∃ χ : T ⟶ catInfinity.{v}, AreHomotopic χ' (largeOppositeClassifier χ) := by
  obtain ⟨ψ, hψ⟩ := opEquivalence.functor.map_surjective (χ' ≫ catInfinity.oppositeIso.inv)
  obtain ⟨s, -, hs⟩ := (categoricalEquivalences_iff_exists_inverse _).1
    catInfinityOpposite_equivalence.{v}
  replace hs := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs).comp_left ψ
  rw [Category.comp_id, ← Category.assoc] at hs
  refine ⟨ψ ≫ s, ?_⟩
  have h := hs.op.symm.comp_right catInfinity.oppositeIso.hom
  have hψ' : opFunctor.map ψ ≫ catInfinity.oppositeIso.hom = χ' := by
    have h1 : opFunctor.map ψ = χ' ≫ catInfinity.oppositeIso.inv := hψ
    rw [h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rwa [hψ'] at h

private theorem isKappaCompactlyGenerated_of_categoricalEquivalences_rev
    {C C' : SmallQuasicategory.{max u v}} {a : C.1 ⟶ C'.1}
    (ha : SSet.categoricalEquivalences a) {κ : Cardinal.{u}}
    (hC' : IsKappaCompactlyGeneratedQuasicategory.{u, max u v} C'.1 κ) :
    IsKappaCompactlyGeneratedQuasicategory.{u, max u v} C.1 κ := by
  let : C.1.Quasicategory := C.2
  let : C'.1.Quasicategory := C'.2
  obtain ⟨a', ha₁, ha₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse a).1 ha
  have ha' : SSet.categoricalEquivalences a' :=
    (SSet.categoricalEquivalences_iff_exists_inverse a').2 ⟨a, ha₂, ha₁⟩
  exact ⟨(isPresentableQuasicategory_iff_of_categoricalEquivalences ha).2 hC'.1,
    isKappaAccessibleQuasicategory_of_categoricalEquivalences ha' hC'.2⟩

private theorem preservesKappaCompact_of_areEquivalentFunctors
    {C D C' D' : SmallQuasicategory.{max u v}} {F : C.1 ⟶ D.1} {F' : C'.1 ⟶ D'.1}
    (hFF : AreEquivalentFunctors F F') {κ : Cardinal.{u}}
    (hF' : ∀ x' : C'.1 _⦋0⦌, IsKappaCompactObject.{max u v, u, u} κ x' →
      IsKappaCompactObject.{max u v, u, u} κ (F'.app (op ⦋0⦌) x')) :
    ∀ x : C.1 _⦋0⦌, IsKappaCompactObject.{max u v, u, u} κ x →
      IsKappaCompactObject.{max u v, u, u} κ (F.app (op ⦋0⦌) x) := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : C'.1.Quasicategory := C'.2
  let : D'.1.Quasicategory := D'.2
  obtain ⟨a, b, ha, hb, hab⟩ := hFF
  obtain ⟨b', hb₁, hb₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse b).1 hb
  have hb' : SSet.categoricalEquivalences b' :=
    (SSet.categoricalEquivalences_iff_exists_inverse b').2 ⟨b, hb₂, hb₁⟩
  have hb₁H : AreHomotopic (b ≫ b') (𝟙 D.1) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hb₁
  intro x hx
  have hax := isKappaCompactObject_of_categoricalEquivalences ha hx
  have hF'ax := hF' _ hax
  have hbFx := isKappaCompactObject_of_areHomotopic hab.symm hF'ax
  have hb'bFx := isKappaCompactObject_of_categoricalEquivalences hb' hbFx
  have hHomF : AreHomotopic ((F ≫ b) ≫ b') F := by
    simpa only [Category.assoc, Category.comp_id] using hb₁H.comp_left F
  exact isKappaCompactObject_of_areHomotopic hHomF hb'bFx

private theorem areHomotopic_of_comp_prLKappa_ι (κ : Cardinal.{u}) {T : SSet.{max u v + 1}}
    {f g : T ⟶ (prLKappa.{u, v} κ : SSet.{max u v + 1})}
    (h : AreHomotopic (f ≫ (prLKappa.{u, v} κ).ι) (g ≫ (prLKappa.{u, v} κ).ι)) :
    AreHomotopic f g :=
  areHomotopic_of_comp_catInfinitySubcategory_ι (prLKappa_id κ)
    (fun _ _ _ _ _ hf hg ↦ ⟨preservesSmallColimits_comp hf.1 hg.1, fun x hx ↦ hg.2 _ (hf.2 x hx)⟩)
    (fun ha hC' ↦ isKappaCompactlyGenerated_of_categoricalEquivalences_rev ha hC')
    (fun {C D C' D'} _ _ {_ _} hFF hf' ↦
      let : C.1.Quasicategory := C.2
      let : D.1.Quasicategory := D.2
      let : C'.1.Quasicategory := C'.2
      let : D'.1.Quasicategory := D'.2
      ⟨(hFF.preservesSmallColimits_iff.{u}).2 hf'.1,
        preservesKappaCompact_of_areEquivalentFunctors hFF hf'.2⟩)
    h

private theorem areHomotopic_of_comp_prRKappa_ι (κ : Cardinal.{u}) {T : SSet.{max u v + 1}}
    {f g : T ⟶ (prRKappa.{u, v} κ : SSet.{max u v + 1})}
    (h : AreHomotopic (f ≫ (prRKappa.{u, v} κ).ι) (g ≫ (prRKappa.{u, v} κ).ι)) :
    AreHomotopic f g :=
  areHomotopic_of_comp_catInfinitySubcategory_ι (prRKappa_id κ)
    (fun _ _ _ _ _ hf hg ↦ ⟨hf.1.comp hg.1,
      fun q hq ↦ (congrArg IsLimitDiagram (Category.assoc q _ _)).mp (hg.2 _ (hf.2 _ hq))⟩)
    (fun ha hC' ↦ isKappaCompactlyGenerated_of_categoricalEquivalences_rev ha hC')
    (fun {C D C' D'} _ _ {_ _} hFF hf' ↦ by
      let : C.1.Quasicategory := C.2
      let : D.1.Quasicategory := D.2
      let : C'.1.Quasicategory := C'.2
      let : D'.1.Quasicategory := D'.2
      obtain ⟨a, b, ha, hb, hab⟩ := id hFF
      exact ⟨(isSmallKappaContinuous_iff_of_homotopic_equivalences ha hb hab.symm κ).2 hf'.1,
        (preservesSmallLimitDiagrams_iff_of_areEquivalentFunctors hFF).2 hf'.2⟩)
    h

private abbrev prRAtOppositeInclusion :
    (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}).op ⟶
      ambientOppositeCatInfinity.{max (u + 1) w} :=
  opFunctor.map prRAt.{u, max (u + 1) w}.ι ≫ catInfinity.oppositeIso.{max (u + 1) w}.hom

private theorem areHomotopic_of_comp_prRAtOppositeInclusion
    {T : SSet.{max (u + 1) w + 1}}
    {f g : T ⟶ (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}).op}
    (h : AreHomotopic (f ≫ prRAtOppositeInclusion.{u, w}) (g ≫ prRAtOppositeInclusion.{u, w})) :
    AreHomotopic f g := by
  let S_R := (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})
  let : S_R.Quasicategory := quasicategory_prRAt.{u, max (u + 1) w}
  let : S_R.op.Quasicategory := quasicategory_op
  let : catInfinity.{max (u + 1) w}.op.Quasicategory := quasicategory_op
  have h1 : AreHomotopic (f ≫ opFunctor.map prRAt.{u, max (u + 1) w}.ι)
      (g ≫ opFunctor.map prRAt.{u, max (u + 1) w}.ι) := by
    simpa only [prRAtOppositeInclusion, Category.assoc, Iso.hom_inv_id, Category.comp_id] using
      h.comp_right catInfinity.oppositeIso.{max (u + 1) w}.inv
  let f' : T.op ⟶ S_R := opFunctor.map f ≫ (opFunctorCompOpFunctorIso.app S_R).hom
  let g' : T.op ⟶ S_R := opFunctor.map g ≫ (opFunctorCompOpFunctorIso.app S_R).hom
  have hNat (k : T ⟶ S_R.op) :
      (opFunctor.map k ≫ (opFunctorCompOpFunctorIso.app S_R).hom) ≫
          prRAt.{u, max (u + 1) w}.ι =
        opFunctor.map (k ≫ opFunctor.map prRAt.{u, max (u + 1) w}.ι) ≫
          (opFunctorCompOpFunctorIso.app catInfinity.{max (u + 1) w}).hom := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  have h2 : AreHomotopic (f' ≫ prRAt.{u, max (u + 1) w}.ι) (g' ≫ prRAt.{u, max (u + 1) w}.ι) := by
    rw [hNat f, hNat g]
    exact h1.op.comp_right _
  have h3 : AreHomotopic f' g' := areHomotopic_of_comp_prRAt_ι.{u, max (u + 1) w} h2
  have hBack (k : T ⟶ S_R.op) :
      (opFunctorCompOpFunctorIso.app T).inv ≫
        opFunctor.map (opFunctor.map k ≫ (opFunctorCompOpFunctorIso.app S_R).hom) = k := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  have h4 := h3.op.comp_left (opFunctorCompOpFunctorIso.app T).inv
  rwa [hBack f, hBack g] at h4

private abbrev prLUniversalProjection :
    universalLargeCocartesianTotal (prLAt.{u, max (u + 1) w}.ι) ⟶
      (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}) :=
  universalLargeCocartesianProjection (prLAt.{u, max (u + 1) w}.ι)

private theorem isCartesianFibration_prLUniversalProjection :
    IsCartesianFibration prLUniversalProjection.{u, w} := by
  let V := prLUniversalProjection.{u, w}
  let L := SSet.uliftFunctor.{max (u + 1) w + 1, max (u + 1) w}
  have hClass := classifiesLargeCocartesianFibration_universal (prLAt.{u, max (u + 1) w}.ι)
  refine (isCartesianFibration_iff_forall_associatedLeft_hasRightAdjoint hClass.1).2
    fun e f hf ↦ ?_
  let hpInner : InnerFibration V :=
    (isCocartesianFibration_iff_exists_isCocartesianEdge V).1 hClass.1 |>.1
  let (t : (Δ[0] : SSet.{max (u + 1) w + 1}) ⟶ _) : (pullback V t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd V t)
  obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{max (u + 1) w}) (F : C.1 ⟶ D.1),
      e ≫ prLAt.{u, max (u + 1) w}.ι = catInfinityEdgeOf F :=
    ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let : (L.obj D.1).Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  have hMem0 : SSet.yonedaEquiv (catInfinityEdgeOf F) ∈
      prLAt.{u, max (u + 1) w}.obj (op ⦋1⦌) := by
    rw [← hF, SSet.yonedaEquiv_comp]; exact (SSet.yonedaEquiv e).property
  have hMem := (mem_prLAt_edgeEquiv_symm_iff.{u, max (u + 1) w} F).1 hMem0
  obtain ⟨G, hAdj⟩ :=
    (PresentableAdjointFunctor.exists_rightAdjoint_iff_preservesSmallColimits_inAmbient
      F hMem.1 hMem.2.1).2 hMem.2.2
  have hAdjL : IsQuasicategoryLeftAdjoint (L.map F) (L.map G) := hAdj.uliftFunctor_map
  obtain ⟨a, b, ha, hb, hab⟩ := hClass.areEquivalentFunctors_edgePushforward e hf hF
  obtain ⟨a', -, ha₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse a).1 ha
  refine ⟨b ≫ L.map G ≫ a', hAdjL.of_categoricalEquivalences ha hb hab ?_⟩
  have h1 : AreHomotopic ((b ≫ L.map G ≫ a') ≫ a) ((b ≫ L.map G) ≫ (a' ≫ a)) := by
    simp only [Category.assoc]; exact .refl _
  have h2 : AreHomotopic ((b ≫ L.map G) ≫ (a' ≫ a)) (b ≫ L.map G) := by
    have h2' := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ha₂).comp_left (b ≫ L.map G)
    rwa [Category.comp_id] at h2'
  exact h1.trans h2

private theorem exists_classifiesLargeCartesian_prLUniversalProjection :
    ∃ χ : (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}) ⟶
        ambientOppositeCatInfinity.{max (u + 1) w},
      ClassifiesLargeCartesianFibration prLUniversalProjection.{u, w} χ := by
  have hCart := isCartesianFibration_prLUniversalProjection.{u, w}
  have hClass := classifiesLargeCocartesianFibration_universal (prLAt.{u, max (u + 1) w}.ι)
  refine (exists_classifiesLargeCartesianFibration_iff hCart).2 fun s ↦ ?_
  obtain ⟨f, hf⟩ := hClass.exists_lifted_fiber_equivalence s
  let C := catInfinity.vertexEquiv (SSet.yonedaEquiv (s ≫ prLAt.{u, max (u + 1) w}.ι))
  let L := SSet.uliftFunctor.{max (u + 1) w + 1, max (u + 1) w}
  let : C.1.Quasicategory := C.2
  let : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let : InnerFibration prLUniversalProjection.{u, w} := hCart.innerFibration
  let : (pullback prLUniversalProjection.{u, w} s).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd prLUniversalProjection.{u, w} s)
  obtain ⟨g, hg₁, hg₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf
  exact (isEssentiallySmallQuasicategory_iff_exists_ulift _).2
    ⟨C, g, .of_categoricalEquivalences _
      ((SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hg₂, hg₁⟩)⟩

private def prLCartesianAmbientClassifier :
    (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}) ⟶
      ambientOppositeCatInfinity.{max (u + 1) w} :=
  exists_classifiesLargeCartesian_prLUniversalProjection.{u, w}.choose

private theorem classifiesLargeCartesian_prLUniversalProjection :
    ClassifiesLargeCartesianFibration prLUniversalProjection.{u, w}
      prLCartesianAmbientClassifier.{u, w} :=
  exists_classifiesLargeCartesian_prLUniversalProjection.{u, w}.choose_spec

attribute [irreducible] prLCartesianAmbientClassifier

private def prLOppositeRawClassifier :
    (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}).op ⟶
      catInfinity.{max (u + 1) w} :=
  opFunctor.map
      (prLCartesianAmbientClassifier.{u, w} ≫ catInfinity.oppositeIso.{max (u + 1) w}.inv) ≫
    (opFunctorCompOpFunctorIso.app catInfinity.{max (u + 1) w}).hom

private theorem oppositeOf_prLOppositeRawClassifier :
    (opFunctorCompOpFunctorIso.app
        (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})).inv ≫
      opFunctor.map prLOppositeRawClassifier.{u, w} ≫
        catInfinity.oppositeIso.{max (u + 1) w}.hom =
      prLCartesianAmbientClassifier.{u, w} := by
  have h1 : (opFunctorCompOpFunctorIso.app
      (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})).inv ≫
      opFunctor.map prLOppositeRawClassifier.{u, w} =
      prLCartesianAmbientClassifier.{u, w} ≫ catInfinity.oppositeIso.{max (u + 1) w}.inv := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  rw [← Category.assoc, h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem prLOppositeRawClassifier_edge_rightAdjoint_equivalent
    (eL : (Δ[1] : SSet.{max (u + 1) w + 1}) ⟶
      (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}))
    {C D C' D' : SmallQuasicategory.{max (u + 1) w}}
    {F : C.1 ⟶ D.1} {G : D.1 ⟶ C.1} {G' : D'.1 ⟶ C'.1}
    (hF : eL ≫ prLAt.{u, max (u + 1) w}.ι = catInfinityEdgeOf F)
    (hAdj : IsQuasicategoryLeftAdjoint F G)
    (hG' : localOppositeEdge eL ≫ prLOppositeRawClassifier.{u, w} = catInfinityEdgeOf G') :
    AreEquivalentFunctors G' G := by
  let V := prLUniversalProjection.{u, w}
  let L := SSet.uliftFunctor.{max (u + 1) w + 1, max (u + 1) w}
  have hCocart := classifiesLargeCocartesianFibration_universal (prLAt.{u, max (u + 1) w}.ι)
  have hCart := classifiesLargeCartesian_prLUniversalProjection.{u, w}
  let M := IntervalCorrespondence.ofEdge V eL
  let : InnerFibration V := hCart.1.innerFibration
  let (t : (Δ[0] : SSet.{max (u + 1) w + 1}) ⟶ _) : (pullback V t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd V t)
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : C'.1.Quasicategory := C'.2
  let : D'.1.Quasicategory := D'.2
  let : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let : (L.obj D.1).Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  let : (L.obj C'.1).Quasicategory := (quasicategory_ulift_iff C'.1).2 C'.2
  let : (L.obj D'.1).Quasicategory := (quasicategory_ulift_iff D'.1).2 D'.2
  have hMCart : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback V eL) hCart.1
  have hMCocart : IsCocartesianFibration M.projection :=
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback V eL) ((isCocartesianFibration_iff_shared V).1 hCocart.1))
  obtain ⟨f, hf⟩ := M.exists_isAssociatedLeft hMCocart
  obtain ⟨g, hg⟩ := M.exists_isAssociatedRight hMCart
  have hAdjFib : IsQuasicategoryLeftAdjoint f g :=
    ⟨{ toIntervalCorrespondence := M
       sourceQuasicategory := inferInstance
       targetQuasicategory := inferInstance
       cartesian := hMCart
       cocartesian := hMCocart }, hf, hg⟩
  have hfEq : AreEquivalentFunctors f (L.map F) :=
    hCocart.areEquivalentFunctors_edgePushforward eL hf hF
  have hgEqG : AreEquivalentFunctors g (L.map G) :=
    areEquivalentFunctors_rightAdjoint hAdjFib hAdj.uliftFunctor_map hfEq
  have hgEqAmb : AreEquivalentFunctors g
      (L.map (ambientOppositeEdgeFunctor (eL ≫ prLCartesianAmbientClassifier.{u, w}))) :=
    hCart.areEquivalentFunctors_edgePullback eL hg
  have hEdgeEq : eL ≫ prLCartesianAmbientClassifier.{u, w} =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (catInfinityEdgeOf G') ≫
        catInfinity.oppositeIso.{max (u + 1) w}.hom := by
    have hInv : eL ≫ (opFunctorCompOpFunctorIso.app
        (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})).inv ≫
        opFunctor.map prLOppositeRawClassifier.{u, w} =
        (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (catInfinityEdgeOf G') := by
      rw [← hG', Functor.map_comp, ← Category.assoc]
      change _ =
        localOppositeEdge (localOppositeEdge eL) ≫ opFunctor.map prLOppositeRawClassifier.{u, w}
      rw [localOppositeEdge_involutive]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [← oppositeOf_prLOppositeRawClassifier.{u, w}, ← Category.assoc, ← Category.assoc]
    simpa only [Category.assoc] using
      congrArg (· ≫ catInfinity.oppositeIso.{max (u + 1) w}.hom) hInv
  let := (ambientOppositeEdgeSource (eL ≫ prLCartesianAmbientClassifier.{u, w})).2
  let := (ambientOppositeEdgeTarget (eL ≫ prLCartesianAmbientClassifier.{u, w})).2
  have hAmbEq : AreEquivalentFunctors
      (ambientOppositeEdgeFunctor (eL ≫ prLCartesianAmbientClassifier.{u, w})) G' := by
    rw [hEdgeEq]; exact areEquivalentFunctors_ambientOppositeEdgeFunctor G'
  have hLift : AreEquivalentFunctors (L.map G') (L.map G) :=
    (areEquivalentFunctors_uliftFunctor_map hAmbEq).symm.trans (hgEqAmb.symm.trans hgEqG)
  exact .of_ulift hLift

private theorem range_prLOppositeRawClassifier_le_prRAt :
    Subcomplex.range prLOppositeRawClassifier.{u, w} ≤ prRAt.{u, max (u + 1) w} := by
  apply isEdgeDeterminedSubcomplex_prRAt.{u, max (u + 1) w}
  intro e'
  let S_L := (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})
  let eL : (Δ[1] : SSet.{max (u + 1) w + 1}) ⟶ S_L :=
    localOppositeEdge e' ≫ (opFunctorCompOpFunctorIso.app S_L).hom
  have he' : localOppositeEdge eL = e' := by
    dsimp only [eL]
    rw [localOppositeEdge, Functor.map_comp, ← Category.assoc]
    change localOppositeEdge (localOppositeEdge e') ≫
      opFunctor.map (opFunctorCompOpFunctorIso.app S_L).hom = e'
    rw [localOppositeEdge_involutive]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{max (u + 1) w}) (F : C.1 ⟶ D.1),
      eL ≫ prLAt.{u, max (u + 1) w}.ι = catInfinityEdgeOf F :=
    ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  obtain ⟨D', C', G', hG'⟩ : ∃ (D' C' : SmallQuasicategory.{max (u + 1) w}) (G' : D'.1 ⟶ C'.1),
      e' ≫ prLOppositeRawClassifier.{u, w} = catInfinityEdgeOf G' :=
    ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : C'.1.Quasicategory := C'.2
  let : D'.1.Quasicategory := D'.2
  have hMemF0 : SSet.yonedaEquiv (catInfinityEdgeOf F) ∈
      prLAt.{u, max (u + 1) w}.obj (op ⦋1⦌) := by
    rw [← hF, SSet.yonedaEquiv_comp]; exact (SSet.yonedaEquiv eL).property
  have hMemF := (mem_prLAt_edgeEquiv_symm_iff.{u, max (u + 1) w} F).1 hMemF0
  obtain ⟨G, hAdj⟩ :=
    (PresentableAdjointFunctor.exists_rightAdjoint_iff_preservesSmallColimits_inAmbient
      F hMemF.1 hMemF.2.1).2 hMemF.2.2
  have hGAccLim :=
    (PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient
      G hMemF.2.1 hMemF.1).1 ⟨F, hAdj⟩
  have hEqG : AreEquivalentFunctors G' G :=
    prLOppositeRawClassifier_edge_rightAdjoint_equivalent.{u, w} eL hF hAdj (by rwa [he'])
  obtain ⟨a, b, ha, hb, -⟩ := id hEqG
  have hD' : IsPresentableQuasicategory.{u, max (u + 1) w} D'.1 :=
    (isPresentableQuasicategory_iff_of_categoricalEquivalences ha).2 hMemF.2.1
  have hC' : IsPresentableQuasicategory.{u, max (u + 1) w} C'.1 :=
    (isPresentableQuasicategory_iff_of_categoricalEquivalences hb).2 hMemF.1
  have hMemG' : SSet.yonedaEquiv (catInfinityEdgeOf G') ∈
      prRAt.{u, max (u + 1) w}.obj (op ⦋1⦌) :=
    (mem_prRAt_edgeEquiv_symm_iff.{u, max (u + 1) w} G').2
      ⟨hD', hC', (hEqG.isAccessibleFunctor_iff hD' hC').2 hGAccLim.1,
        (hEqG.preservesSmallLimits_iff.{u}).2 hGAccLim.2⟩
  rw [← hG'] at hMemG'
  exact subcomplex_range_le_of_yonedaEquiv_mem hMemG'

private def prLOppositeLiftedClassifier :
    (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}).op ⟶
      (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}) :=
  Subcomplex.lift prLOppositeRawClassifier.{u, w} range_prLOppositeRawClassifier_le_prRAt.{u, w}

private def prLAtDuality :
    (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}) ⟶
      (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}).op :=
  (opFunctorCompOpFunctorIso.app
      (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})).inv ≫
    opFunctor.map prLOppositeLiftedClassifier.{u, w}

private theorem prLAtDuality_comp_prRAtOppositeInclusion :
    prLAtDuality.{u, w} ≫ prRAtOppositeInclusion.{u, w} =
      prLCartesianAmbientClassifier.{u, w} := by
  dsimp only [prLAtDuality, prRAtOppositeInclusion, prLOppositeLiftedClassifier]
  rw [Category.assoc, ← Category.assoc (opFunctor.map _), ← Functor.map_comp,
    Subcomplex.lift_ι]
  exact oppositeOf_prLOppositeRawClassifier.{u, w}

private theorem classifiesLargeCartesian_prLAtDuality :
    ClassifiesLargeCartesianFibration prLUniversalProjection.{u, w}
      (prLAtDuality.{u, w} ≫ prRAtOppositeInclusion.{u, w}) := by
  rw [prLAtDuality_comp_prRAtOppositeInclusion]
  exact classifiesLargeCartesian_prLUniversalProjection.{u, w}

private theorem prLAtDuality_edge_rightAdjoint_equivalent
    (eL : (Δ[1] : SSet.{max (u + 1) w + 1}) ⟶
      (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}))
    {C D C' D' : SmallQuasicategory.{max (u + 1) w}}
    {F : C.1 ⟶ D.1} {G : D.1 ⟶ C.1} {G' : D'.1 ⟶ C'.1}
    (hF : eL ≫ prLAt.{u, max (u + 1) w}.ι = catInfinityEdgeOf F)
    (hAdj : IsQuasicategoryLeftAdjoint F G)
    (hG' : (((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (eL ≫ prLAtDuality.{u, w})) ≫
      (opFunctorCompOpFunctorIso.app
        (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})).hom) ≫
        prRAt.{u, max (u + 1) w}.ι = catInfinityEdgeOf G') :
    AreEquivalentFunctors G' G := by
  have hSimp : (((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (eL ≫ prLAtDuality.{u, w})) ≫
      (opFunctorCompOpFunctorIso.app
        (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})).hom) ≫
        prRAt.{u, max (u + 1) w}.ι =
      localOppositeEdge eL ≫ prLOppositeRawClassifier.{u, w} := by
    have h1 : ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (eL ≫ prLAtDuality.{u, w})) ≫
        (opFunctorCompOpFunctorIso.app
          (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})).hom =
        localOppositeEdge eL ≫ prLOppositeLiftedClassifier.{u, w} := by
      have hSub : opFunctor.map (eL ≫ prLAtDuality.{u, w}) ≫
          (opFunctorCompOpFunctorIso.app _).hom =
          opFunctor.map eL ≫ prLOppositeLiftedClassifier.{u, w} := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      rw [Category.assoc, hSub, ← Category.assoc]
    rw [h1, Category.assoc]
    exact congrArg (localOppositeEdge eL ≫ ·) (Subcomplex.lift_ι _ _)
  rw [hSimp] at hG'
  exact prLOppositeRawClassifier_edge_rightAdjoint_equivalent eL hF hAdj hG'

private theorem prLAtDuality_vertex_categoricalEquivalence
    (x : (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}) _⦋0⦌) :
    ∃ e : (catInfinity.vertexEquiv (opObjEquiv (prLAtDuality.{u, w}.app (op ⦋0⦌) x)).val).1 ⟶
        (catInfinity.vertexEquiv x.val).1,
      SSet.categoricalEquivalences e := by
  let C := catInfinity.vertexEquiv x.val
  let C' := catInfinity.vertexEquiv (opObjEquiv (prLAtDuality.{u, w}.app (op ⦋0⦌) x)).val
  let : C.1.Quasicategory := C.2
  let eL : (Δ[1] : SSet.{max (u + 1) w + 1}) ⟶
      (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}) := SSet.const x
  have hConstL : eL ≫ prLAt.{u, max (u + 1) w}.ι = SSet.const x.val :=
    SSet.const_comp _ _
  have hCL (i : Fin 2) : catInfinity.vertexEquiv
      (SSet.yonedaEquiv (stdSimplex.δ i ≫ (eL ≫ prLAt.{u, max (u + 1) w}.ι))) = C := by
    rw [hConstL, SSet.comp_const, SSet.yonedaEquiv_const]
  obtain ⟨F, hF⟩ := exists_eq_catInfinityEdgeOf (eL ≫ prLAt.{u, max (u + 1) w}.ι) (hCL 1) (hCL 0)
  have hMemF0 : SSet.yonedaEquiv (catInfinityEdgeOf F) ∈
      prLAt.{u, max (u + 1) w}.obj (op ⦋1⦌) := by
    rw [← hF, SSet.yonedaEquiv_comp]; exact (SSet.yonedaEquiv eL).property
  have hMemF := (mem_prLAt_edgeEquiv_symm_iff.{u, max (u + 1) w} F).1 hMemF0
  obtain ⟨G, hAdj⟩ :=
    (PresentableAdjointFunctor.exists_rightAdjoint_iff_preservesSmallColimits_inAmbient
      F hMemF.1 hMemF.2.1).2 hMemF.2.2
  let eR := (((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (eL ≫ prLAtDuality.{u, w})) ≫
    (opFunctorCompOpFunctorIso.app
      (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})).hom) ≫
    prRAt.{u, max (u + 1) w}.ι
  have heRConst : eR = SSet.const (opObjEquiv (prLAtDuality.{u, w}.app (op ⦋0⦌) x)).val := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    have hNat := ConcreteCategory.congr_hom
      (prLAtDuality.{u, w}.naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op) x
    exact congrArg Subtype.val (congrArg opObjEquiv hNat)
  have hCR (i : Fin 2) : catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ i ≫ eR)) = C' := by
    rw [heRConst, SSet.comp_const, SSet.yonedaEquiv_const]
  obtain ⟨G', hG'⟩ := exists_eq_catInfinityEdgeOf eR (hCR 1) (hCR 0)
  obtain ⟨a, -, ha, -⟩ := prLAtDuality_edge_rightAdjoint_equivalent eL hF hAdj hG'
  exact ⟨a, ha⟩

private abbrev prRUniversalProjection :
    pullback ambientUniversalProjection.{max (u + 1) w}.hom prRAtOppositeInclusion.{u, w} ⟶
      (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}).op :=
  pullback.snd ambientUniversalProjection.{max (u + 1) w}.hom prRAtOppositeInclusion.{u, w}

private theorem classifiesLargeCartesian_prRUniversalProjection :
    ClassifiesLargeCartesianFibration prRUniversalProjection.{u, w}
      prRAtOppositeInclusion.{u, w} :=
  ⟨isCartesianFibration_ambientPullback _, .of_iso (Iso.refl _) (Category.id_comp _)⟩

private theorem isCocartesianFibration_prRUniversalProjection :
    IsCocartesianFibration prRUniversalProjection.{u, w} := by
  let P := prRUniversalProjection.{u, w}
  let L := SSet.uliftFunctor.{max (u + 1) w + 1, max (u + 1) w}
  have hClass := classifiesLargeCartesian_prRUniversalProjection.{u, w}
  refine hClass.1.isCocartesianFibration_iff_forall_associatedRight_hasLeftAdjoint.2
    fun e g hg ↦ ?_
  let : InnerFibration P := hClass.1.innerFibration
  let (t : (Δ[0] : SSet.{max (u + 1) w + 1}) ⟶ _) : (pullback P t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd P t)
  let S_R := (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})
  let e' : (Δ[1] : SSet.{max (u + 1) w + 1}) ⟶ S_R :=
    localOppositeEdge e ≫ (opFunctorCompOpFunctorIso.app S_R).hom
  obtain ⟨D, C, G, hG⟩ : ∃ (D C : SmallQuasicategory.{max (u + 1) w}) (G : D.1 ⟶ C.1),
      e' ≫ prRAt.{u, max (u + 1) w}.ι = catInfinityEdgeOf G :=
    ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let : (L.obj D.1).Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  have hMem0 : SSet.yonedaEquiv (catInfinityEdgeOf G) ∈
      prRAt.{u, max (u + 1) w}.obj (op ⦋1⦌) := by
    rw [← hG, SSet.yonedaEquiv_comp]; exact (SSet.yonedaEquiv e').property
  have hMem := (mem_prRAt_edgeEquiv_symm_iff.{u, max (u + 1) w} G).1 hMem0
  obtain ⟨F, hAdj⟩ :=
    (PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient
      G hMem.1 hMem.2.1).2 hMem.2.2
  have hAdjL : IsQuasicategoryLeftAdjoint (L.map F) (L.map G) := hAdj.uliftFunctor_map
  have hEdgeEq : e ≫ prRAtOppositeInclusion.{u, w} =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (catInfinityEdgeOf G) ≫
        catInfinity.oppositeIso.{max (u + 1) w}.hom := by
    have hInv : e ≫ opFunctor.map prRAt.{u, max (u + 1) w}.ι =
        (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (catInfinityEdgeOf G) := by
      have h1 : localOppositeEdge (localOppositeEdge e) ≫
          opFunctor.map (opFunctorCompOpFunctorIso.app S_R).hom = e := by
        rw [localOppositeEdge_involutive]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      have h2 : (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (e' ≫ prRAt.{u, max (u + 1) w}.ι) =
          (localOppositeEdge (localOppositeEdge e) ≫
            opFunctor.map (opFunctorCompOpFunctorIso.app S_R).hom) ≫
            opFunctor.map prRAt.{u, max (u + 1) w}.ι := by
        dsimp only [e', localOppositeEdge]
        simp only [Functor.map_comp, Category.assoc]
      rw [← hG, h2, h1]
    dsimp only [prRAtOppositeInclusion]
    rw [← Category.assoc]
    exact congrArg (· ≫ catInfinity.oppositeIso.{max (u + 1) w}.hom) hInv
  let := (ambientOppositeEdgeSource (e ≫ prRAtOppositeInclusion.{u, w})).2
  let := (ambientOppositeEdgeTarget (e ≫ prRAtOppositeInclusion.{u, w})).2
  have hAmbEq : AreEquivalentFunctors
      (ambientOppositeEdgeFunctor (e ≫ prRAtOppositeInclusion.{u, w})) G := by
    rw [hEdgeEq]; exact areEquivalentFunctors_ambientOppositeEdgeFunctor G
  have hgEq : AreEquivalentFunctors g (L.map G) :=
    (hClass.areEquivalentFunctors_edgePullback e hg).trans
      (areEquivalentFunctors_uliftFunctor_map hAmbEq)
  obtain ⟨b, a, hb, ha, hba⟩ := hgEq.symm
  obtain ⟨a', ha₁, ha₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse a).1 ha
  obtain ⟨b', hb₁, hb₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse b).1 hb
  have ha' : SSet.categoricalEquivalences a' :=
    (SSet.categoricalEquivalences_iff_exists_inverse a').2 ⟨a, ha₂, ha₁⟩
  have hb' : SSet.categoricalEquivalences b' :=
    (SSet.categoricalEquivalences_iff_exists_inverse b').2 ⟨b, hb₂, hb₁⟩
  refine ⟨a' ≫ L.map F ≫ b, hAdjL.of_categoricalEquivalences ha' hb' ?_ ?_⟩
  · have h1 : AreHomotopic ((a' ≫ L.map F ≫ b) ≫ b') ((a' ≫ L.map F) ≫ (b ≫ b')) := by
      simp only [Category.assoc]; exact .refl _
    have h2 : AreHomotopic ((a' ≫ L.map F) ≫ (b ≫ b')) (a' ≫ L.map F) := by
      simpa only [Category.assoc, Category.comp_id] using
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hb₁).comp_left (a' ≫ L.map F)
    exact h1.trans h2
  · have h1 := (hba.comp_left b').comp_right a'
    have h2 : AreHomotopic (b' ≫ (L.map G ≫ a) ≫ a') (b' ≫ L.map G) := by
      simpa only [Category.assoc, Category.comp_id] using
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ha₁).comp_left (b' ≫ L.map G)
    have h3 : AreHomotopic (b' ≫ (b ≫ g) ≫ a') (g ≫ a') := by
      simpa only [Category.assoc, Category.id_comp] using
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hb₂).comp_right (g ≫ a')
    simp only [Category.assoc] at h1
    exact h3.symm.trans (h1.symm.trans h2)

private theorem exists_classifiesLargeCocartesian_prRUniversalProjection :
    ∃ ψ : (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}).op ⟶
        catInfinity.{max (u + 1) w},
      ClassifiesLargeCocartesianFibration prRUniversalProjection.{u, w} ψ := by
  let P := prRUniversalProjection.{u, w}
  let S_R := (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})
  let L := SSet.uliftFunctor.{max (u + 1) w + 1, max (u + 1) w}
  have hc := isCocartesianFibration_prRUniversalProjection.{u, w}
  have hCart := classifiesLargeCartesian_prRUniversalProjection.{u, w}
  have hOpEssSmall : ∀ t : (Δ[0] : SSet.{max (u + 1) w + 1}) ⟶ S_R.op.op,
      IsEssentiallySmallQuasicategory.{max (u + 1) w} (pullback (opFunctor.map P) t) := by
    intro t
    let : opFunctor.{max (u + 1) w + 1}.IsEquivalence := opEquivalence.isEquivalence_functor
    let v : S_R.op _⦋0⦌ := opObjEquiv (SSet.yonedaEquiv t)
    let sv : (Δ[0] : SSet.{max (u + 1) w + 1}) ⟶ S_R.op := SSet.const v
    have ht : (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map sv = t := by
      have hL : (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map sv =
          SSet.const (opObjEquiv.symm v) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z; rfl
      have hR : t = SSet.const (SSet.yonedaEquiv t) := by
        rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
      rw [hL, hR]
      exact congrArg SSet.const (Equiv.symm_apply_apply opObjEquiv (SSet.yonedaEquiv t))
    let pbOp : IsPullback (opFunctor.map (pullback.fst P sv))
        (opFunctor.map (pullback.snd P sv) ≫ (stdSimplex.opIso ⦋0⦌).hom)
        (opFunctor.map P) t :=
      ((IsPullback.of_hasPullback P sv).map opFunctor).of_iso
        (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌) (Iso.refl _)
        (by simp) (by simp) (by simp)
        (by rw [Iso.refl_hom, Category.comp_id, ← ht, Iso.hom_inv_id_assoc])
    obtain ⟨k, hk⟩ := hCart.exists_fiber_equivalence sv
    let C := ambientOppositeVertex (sv ≫ prRAtOppositeInclusion.{u, w})
    let : C.1.Quasicategory := C.2
    let : C.1.op.Quasicategory := quasicategory_op
    let : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
    let : (L.obj C.1).op.Quasicategory := quasicategory_op
    let : InnerFibration P := hCart.1.innerFibration
    let : InnerFibration (opFunctor.map P) := hc.innerFibration
    let : (pullback P sv).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd P sv)
    let : (pullback P sv).op.Quasicategory := quasicategory_op
    let : (pullback (opFunctor.map P) t).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd (opFunctor.map P) t)
    let C_op : SmallQuasicategory.{max (u + 1) w} := ⟨C.1.op, inferInstance⟩
    let : (L.obj C_op.1).Quasicategory := (quasicategory_ulift_iff C_op.1).2 C_op.2
    let isoLiftOp : L.obj C_op.1 ≅ (L.obj C.1).op := Iso.refl _
    exact (isEssentiallySmallQuasicategory_iff_exists_ulift _).2
      ⟨C_op, isoLiftOp.hom ≫ opFunctor.map k ≫ pbOp.isoPullback.hom,
        .of_categoricalEquivalences _
          (categoricalEquivalences.comp_mem _ _
            (categoricalEquivalences.of_isIso isoLiftOp.hom)
            (categoricalEquivalences.comp_mem _ _
              ((categoricalEquivalences_op_iff k).2 hk.categoricalEquivalences)
              (categoricalEquivalences.of_isIso pbOp.isoPullback.hom)))⟩
  obtain ⟨χ', hχ'⟩ := (exists_classifiesLargeCartesianFibration_iff hc).2 hOpEssSmall
  obtain ⟨ψ, hψ⟩ := exists_areHomotopic_largeOppositeClassifier χ'
  exact ⟨ψ, hc, hχ'.of_areHomotopic hψ⟩

private def prRCocartesianRawClassifier :
    (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}).op ⟶
      catInfinity.{max (u + 1) w} :=
  exists_classifiesLargeCocartesian_prRUniversalProjection.{u, w}.choose

private theorem classifiesLargeCocartesian_prRUniversalProjection :
    ClassifiesLargeCocartesianFibration prRUniversalProjection.{u, w}
      prRCocartesianRawClassifier.{u, w} :=
  exists_classifiesLargeCocartesian_prRUniversalProjection.{u, w}.choose_spec

attribute [irreducible] prRCocartesianRawClassifier

private theorem prRCocartesianRawClassifier_edge_leftAdjoint_equivalent
    (e : (Δ[1] : SSet.{max (u + 1) w + 1}) ⟶
      (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}).op)
    {C D C' D' : SmallQuasicategory.{max (u + 1) w}}
    {G : D.1 ⟶ C.1} {F : C.1 ⟶ D.1} {F' : C'.1 ⟶ D'.1}
    (hG : (localOppositeEdge e ≫
      (opFunctorCompOpFunctorIso.app
        (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})).hom) ≫
        prRAt.{u, max (u + 1) w}.ι = catInfinityEdgeOf G)
    (hAdj : IsQuasicategoryLeftAdjoint F G)
    (hF' : e ≫ prRCocartesianRawClassifier.{u, w} = catInfinityEdgeOf F') :
    AreEquivalentFunctors F' F := by
  let P := prRUniversalProjection.{u, w}
  let S_R := (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})
  let L := SSet.uliftFunctor.{max (u + 1) w + 1, max (u + 1) w}
  have hCart := classifiesLargeCartesian_prRUniversalProjection.{u, w}
  have hCocart := classifiesLargeCocartesian_prRUniversalProjection.{u, w}
  let M := IntervalCorrespondence.ofEdge P e
  let : InnerFibration P := hCart.1.innerFibration
  let (t : (Δ[0] : SSet.{max (u + 1) w + 1}) ⟶ _) : (pullback P t).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd P t)
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : C'.1.Quasicategory := C'.2
  let : D'.1.Quasicategory := D'.2
  let : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let : (L.obj D.1).Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  let : (L.obj C'.1).Quasicategory := (quasicategory_ulift_iff C'.1).2 C'.2
  let : (L.obj D'.1).Quasicategory := (quasicategory_ulift_iff D'.1).2 D'.2
  have hMCart : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback P e) hCart.1
  have hMCocart : IsCocartesianFibration M.projection :=
    (isCocartesianFibration_iff_shared _).2
      (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
        (IsPullback.of_hasPullback P e) ((isCocartesianFibration_iff_shared P).1 hCocart.1))
  obtain ⟨f, hf⟩ := M.exists_isAssociatedLeft hMCocart
  obtain ⟨g, hg⟩ := M.exists_isAssociatedRight hMCart
  have hAdjFib : IsQuasicategoryLeftAdjoint f g :=
    ⟨{ toIntervalCorrespondence := M
       sourceQuasicategory := inferInstance
       targetQuasicategory := inferInstance
       cartesian := hMCart
       cocartesian := hMCocart }, hf, hg⟩
  have hfEq : AreEquivalentFunctors f (L.map F') :=
    hCocart.areEquivalentFunctors_edgePushforward e hf hF'
  have hEdgeEq : e ≫ prRAtOppositeInclusion.{u, w} =
      (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (catInfinityEdgeOf G) ≫
        catInfinity.oppositeIso.{max (u + 1) w}.hom := by
    have hInv : e ≫ opFunctor.map prRAt.{u, max (u + 1) w}.ι =
        (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (catInfinityEdgeOf G) := by
      have h1 : localOppositeEdge (localOppositeEdge e) ≫
          opFunctor.map (opFunctorCompOpFunctorIso.app S_R).hom = e := by
        rw [localOppositeEdge_involutive]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      have h2 : (stdSimplex.opIso ⦋1⦌).inv ≫
          opFunctor.map ((localOppositeEdge e ≫ (opFunctorCompOpFunctorIso.app S_R).hom) ≫
            prRAt.{u, max (u + 1) w}.ι) =
          (localOppositeEdge (localOppositeEdge e) ≫
            opFunctor.map (opFunctorCompOpFunctorIso.app S_R).hom) ≫
            opFunctor.map prRAt.{u, max (u + 1) w}.ι := by
        dsimp only [localOppositeEdge]
        simp only [Functor.map_comp, Category.assoc]
      rw [← hG, h2, h1]
    dsimp only [prRAtOppositeInclusion]
    rw [← Category.assoc]
    exact congrArg (· ≫ catInfinity.oppositeIso.{max (u + 1) w}.hom) hInv
  let := (ambientOppositeEdgeSource (e ≫ prRAtOppositeInclusion.{u, w})).2
  let := (ambientOppositeEdgeTarget (e ≫ prRAtOppositeInclusion.{u, w})).2
  have hAmbEq : AreEquivalentFunctors
      (ambientOppositeEdgeFunctor (e ≫ prRAtOppositeInclusion.{u, w})) G := by
    rw [hEdgeEq]; exact areEquivalentFunctors_ambientOppositeEdgeFunctor G
  have hgEq : AreEquivalentFunctors g (L.map G) :=
    (hCart.areEquivalentFunctors_edgePullback e hg).trans
      (areEquivalentFunctors_uliftFunctor_map hAmbEq)
  have hfEqF : AreEquivalentFunctors f (L.map F) :=
    areEquivalentFunctors_leftAdjoint hAdjFib hAdj.uliftFunctor_map hgEq
  exact .of_ulift (hfEq.symm.trans hfEqF)

private theorem range_prRCocartesianRawClassifier_le_prLAt :
    Subcomplex.range prRCocartesianRawClassifier.{u, w} ≤ prLAt.{u, max (u + 1) w} := by
  refine isEdgeDeterminedSubcomplex_prLAt.{u, max (u + 1) w} prRCocartesianRawClassifier.{u, w}
    fun (e : (Δ[1] : SSet.{max (u + 1) w + 1}) ⟶
      (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}).op) ↦ ?_
  obtain ⟨D, C, G, hG⟩ := exists_catInfinityEdgeOf_any
    ((localOppositeEdge e ≫
      (opFunctorCompOpFunctorIso.app
        (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})).hom) ≫
      prRAt.{u, max (u + 1) w}.ι)
  obtain ⟨C', D', F', hF'⟩ := exists_catInfinityEdgeOf_any (e ≫ prRCocartesianRawClassifier.{u, w})
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : C'.1.Quasicategory := C'.2
  let : D'.1.Quasicategory := D'.2
  have hMemG0 : SSet.yonedaEquiv (catInfinityEdgeOf G) ∈
      prRAt.{u, max (u + 1) w}.obj (op ⦋1⦌) := by
    rw [← hG, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv (localOppositeEdge e ≫
      (opFunctorCompOpFunctorIso.app
        (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})).hom)).property
  have hMemG := (mem_prRAt_edgeEquiv_symm_iff.{u, max (u + 1) w} G).1 hMemG0
  obtain ⟨F, hAdj⟩ :=
    (PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient
      G hMemG.1 hMemG.2.1).2 hMemG.2.2
  have hFColim : PresheafAmbient.PreservesSmallColimits.{u} F :=
    preservesSmallColimits_of_isQuasicategoryLeftAdjoint hAdj
  have hEqF : AreEquivalentFunctors F' F :=
    prRCocartesianRawClassifier_edge_leftAdjoint_equivalent.{u, w} e hG hAdj hF'
  obtain ⟨a, b, ha, hb, -⟩ := id hEqF
  have hC' : IsPresentableQuasicategory.{u, max (u + 1) w} C'.1 :=
    (isPresentableQuasicategory_iff_of_categoricalEquivalences ha).2 hMemG.2.1
  have hD' : IsPresentableQuasicategory.{u, max (u + 1) w} D'.1 :=
    (isPresentableQuasicategory_iff_of_categoricalEquivalences hb).2 hMemG.1
  have hMemF' : SSet.yonedaEquiv (catInfinityEdgeOf F') ∈
      prLAt.{u, max (u + 1) w}.obj (op ⦋1⦌) :=
    (mem_prLAt_edgeEquiv_symm_iff.{u, max (u + 1) w} F').2
      ⟨hC', hD', (hEqF.preservesSmallColimits_iff.{u}).2 hFColim⟩
  rw [← hF'] at hMemF'
  exact subcomplex_range_le_of_yonedaEquiv_mem hMemF'

private def prRAtDuality :
    (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}).op ⟶
      (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}) :=
  Subcomplex.lift prRCocartesianRawClassifier.{u, w} range_prRCocartesianRawClassifier_le_prLAt.{u, w}

private theorem classifiesLargeCocartesian_prRAtDuality :
    ClassifiesLargeCocartesianFibration prRUniversalProjection.{u, w}
      (prRAtDuality.{u, w} ≫ prLAt.{u, max (u + 1) w}.ι) := by
  rw [prRAtDuality, Subcomplex.lift_ι]
  exact classifiesLargeCocartesian_prRUniversalProjection.{u, w}

private theorem prRAtDuality_edge_leftAdjoint_equivalent
    (e : (Δ[1] : SSet.{max (u + 1) w + 1}) ⟶
      (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}).op)
    {C D C' D' : SmallQuasicategory.{max (u + 1) w}}
    {G : D.1 ⟶ C.1} {F : C.1 ⟶ D.1} {F' : C'.1 ⟶ D'.1}
    (hG : (((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e) ≫
      (opFunctorCompOpFunctorIso.app
        (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})).hom) ≫
        prRAt.{u, max (u + 1) w}.ι = catInfinityEdgeOf G)
    (hAdj : IsQuasicategoryLeftAdjoint F G)
    (hF' : (e ≫ prRAtDuality.{u, w}) ≫ prLAt.{u, max (u + 1) w}.ι = catInfinityEdgeOf F') :
    AreEquivalentFunctors F' F := by
  rw [Category.assoc, prRAtDuality, Subcomplex.lift_ι] at hF'
  exact prRCocartesianRawClassifier_edge_leftAdjoint_equivalent e hG hAdj hF'

private theorem areHomotopic_prLAtDuality_comp_prRAtDuality :
    AreHomotopic (prLAtDuality.{u, w} ≫ prRAtDuality.{u, w})
      (𝟙 (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})) := by
  let pL := prLUniversalProjection.{u, w}
  let pR := prRUniversalProjection.{u, w}
  let qAmb := ambientUniversalProjection.{max (u + 1) w}.hom
  have hCocartL := classifiesLargeCocartesianFibration_universal (prLAt.{u, max (u + 1) w}.ι)
  have hCartL := classifiesLargeCartesian_prLAtDuality.{u, w}
  have hCocartR := classifiesLargeCocartesian_prRAtDuality.{u, w}
  have hCartR := classifiesLargeCartesian_prRUniversalProjection.{u, w}
  have hPbCocart : ClassifiesLargeCocartesianFibration (pullback.snd pR prLAtDuality.{u, w})
      ((prLAtDuality.{u, w} ≫ prRAtDuality.{u, w}) ≫ prLAt.{u, max (u + 1) w}.ι) := by
    rw [Category.assoc]
    exact hCocartR.pullback_snd prLAtDuality.{u, w}
  have hEquivCart : CartesianFibrationsEquivalent pL (pullback.snd pR prLAtDuality.{u, w}) :=
    hCartL.2.trans (.of_iso
      (pullbackLeftPullbackSndIso qAmb prRAtOppositeInclusion.{u, w} prLAtDuality.{u, w}).symm
      (by
        rw [Iso.symm_hom, Iso.inv_comp_eq]
        exact (pullbackLeftPullbackSndIso_hom_snd qAmb prRAtOppositeInclusion.{u, w}
          prLAtDuality.{u, w}).symm))
  have hEquivOp : CartesianFibrationsEquivalent (opFunctor.map pL)
      (opFunctor.map (pullback.snd pR prLAtDuality.{u, w})) :=
    cartesianFibrationsEquivalent_op_of_bicartesian hCocartL.1 hPbCocart.1 hEquivCart
  have hBoth : ClassifiesLargeCocartesianFibration pL
      ((prLAtDuality.{u, w} ≫ prRAtDuality.{u, w}) ≫ prLAt.{u, max (u + 1) w}.ι) :=
    ⟨hCocartL.1, hCocartL.1, hEquivOp.trans hPbCocart.2.2⟩
  have hId : ClassifiesLargeCocartesianFibration pL
      (𝟙 (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}) ≫ prLAt.{u, max (u + 1) w}.ι) := by
    simpa only [Category.id_comp] using hCocartL
  exact areHomotopic_of_comp_prLAt_ι (hBoth.areHomotopic hId)

private theorem areHomotopic_prRAtDuality_comp_prLAtDuality :
    AreHomotopic (prRAtDuality.{u, w} ≫ prLAtDuality.{u, w})
      (𝟙 (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}).op) := by
  let pL := prLUniversalProjection.{u, w}
  let pR := prRUniversalProjection.{u, w}
  have hCocartL := classifiesLargeCocartesianFibration_universal (prLAt.{u, max (u + 1) w}.ι)
  have hCartL := classifiesLargeCartesian_prLAtDuality.{u, w}
  have hCocartR := classifiesLargeCocartesian_prRAtDuality.{u, w}
  have hCartR := classifiesLargeCartesian_prRUniversalProjection.{u, w}
  have hPbCart : ClassifiesLargeCartesianFibration (pullback.snd pL prRAtDuality.{u, w})
      ((prRAtDuality.{u, w} ≫ prLAtDuality.{u, w}) ≫ prRAtOppositeInclusion.{u, w}) := by
    rw [Category.assoc]
    exact hCartL.pullback_snd prRAtDuality.{u, w}
  have hPbCocart : ClassifiesLargeCocartesianFibration (pullback.snd pL prRAtDuality.{u, w})
      (prRAtDuality.{u, w} ≫ prLAt.{u, max (u + 1) w}.ι) :=
    hCocartL.pullback_snd prRAtDuality.{u, w}
  have hEquivOp : CartesianFibrationsEquivalent (opFunctor.map pR)
      (opFunctor.map (pullback.snd pL prRAtDuality.{u, w})) :=
    hCocartR.2.2.trans (hPbCocart.2.2.symm hPbCocart.1
      (isCartesianFibration_ambientPullback _))
  have hEquivCart : CartesianFibrationsEquivalent pR (pullback.snd pL prRAtDuality.{u, w}) :=
    cartesianFibrationsEquivalent_of_op_of_bicartesian hCartR.1 hCocartR.1 hPbCart.1 hPbCocart.1
      hEquivOp
  have hBoth : ClassifiesLargeCartesianFibration pR
      ((prRAtDuality.{u, w} ≫ prLAtDuality.{u, w}) ≫ prRAtOppositeInclusion.{u, w}) :=
    ⟨hCartR.1, hEquivCart.trans hPbCart.2⟩
  have hId : ClassifiesLargeCartesianFibration pR
      (𝟙 (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1}).op ≫
        prRAtOppositeInclusion.{u, w}) := by
    simpa only [Category.id_comp] using hCartR
  exact areHomotopic_of_comp_prRAtOppositeInclusion (hBoth.areHomotopic hId)

private theorem mem_prLKappa_one_iff_prLAtDuality (κ : Cardinal.{u})
    (eL : (Δ[1] : SSet.{max (u + 1) w + 1}) ⟶
      (prLAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})) :
    SSet.yonedaEquiv (eL ≫ prLAt.{u, max (u + 1) w}.ι) ∈
        (prLKappa.{u, max (u + 1) w} κ).obj (op ⦋1⦌) ↔
      SSet.yonedaEquiv
        ((((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (eL ≫ prLAtDuality.{u, w})) ≫
          (opFunctorCompOpFunctorIso.app
            (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})).hom) ≫
            prRAt.{u, max (u + 1) w}.ι) ∈
        (prRKappa.{u, max (u + 1) w} κ).obj (op ⦋1⦌) := by
  obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{max (u + 1) w}) (F : C.1 ⟶ D.1),
      eL ≫ prLAt.{u, max (u + 1) w}.ι = catInfinityEdgeOf F :=
    ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  let eR := (((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (eL ≫ prLAtDuality.{u, w})) ≫
    (opFunctorCompOpFunctorIso.app
      (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})).hom) ≫
    prRAt.{u, max (u + 1) w}.ι
  obtain ⟨D', C', G', hG'⟩ : ∃ (D' C' : SmallQuasicategory.{max (u + 1) w}) (G' : D'.1 ⟶ C'.1),
      eR = catInfinityEdgeOf G' :=
    ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : C'.1.Quasicategory := C'.2
  let : D'.1.Quasicategory := D'.2
  have hMemF0 : SSet.yonedaEquiv (catInfinityEdgeOf F) ∈
      prLAt.{u, max (u + 1) w}.obj (op ⦋1⦌) := by
    rw [← hF, SSet.yonedaEquiv_comp]; exact (SSet.yonedaEquiv eL).property
  have hMemF := (mem_prLAt_edgeEquiv_symm_iff.{u, max (u + 1) w} F).1 hMemF0
  obtain ⟨G, hAdj⟩ :=
    (PresentableAdjointFunctor.exists_rightAdjoint_iff_preservesSmallColimits_inAmbient
      F hMemF.1 hMemF.2.1).2 hMemF.2.2
  have hEqG : AreEquivalentFunctors G' G :=
    prLAtDuality_edge_rightAdjoint_equivalent eL hF hAdj hG'
  change SSet.yonedaEquiv (eL ≫ prLAt.{u, max (u + 1) w}.ι) ∈ _ ↔ SSet.yonedaEquiv eR ∈ _
  rw [hF, hG']
  refine (IsQuasicategoryLeftAdjoint.mem_prLKappa_iff_mem_prRKappa.{u, max (u + 1) w} hAdj κ).trans
    ((mem_prRKappa_edgeEquiv_symm_iff.{u, max (u + 1) w} κ G).trans
      (Iff.trans ?_ (mem_prRKappa_edgeEquiv_symm_iff.{u, max (u + 1) w} κ G').symm))
  obtain ⟨a, b, ha, hb, hab⟩ := id hEqG
  obtain ⟨a', ha₁, ha₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse a).1 ha
  obtain ⟨b', hb₁, hb₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse b).1 hb
  have ha' : SSet.categoricalEquivalences a' :=
    (SSet.categoricalEquivalences_iff_exists_inverse a').2 ⟨a, ha₂, ha₁⟩
  have hb' : SSet.categoricalEquivalences b' :=
    (SSet.categoricalEquivalences_iff_exists_inverse b').2 ⟨b, hb₂, hb₁⟩
  constructor
  · rintro ⟨hD, hC, hCont, hLim⟩
    exact ⟨isKappaCompactlyGenerated_of_categoricalEquivalences_rev.{u, max (u + 1) w} ha hD,
      isKappaCompactlyGenerated_of_categoricalEquivalences_rev.{u, max (u + 1) w} hb hC,
      (isSmallKappaContinuous_iff_of_homotopic_equivalences ha hb hab.symm κ).2 hCont,
      (preservesSmallLimitDiagrams_iff_of_areEquivalentFunctors hEqG).2 hLim⟩
  · rintro ⟨hD', hC', hCont', hLim'⟩
    exact ⟨isKappaCompactlyGenerated_of_categoricalEquivalences_rev.{u, max (u + 1) w} ha' hD',
      isKappaCompactlyGenerated_of_categoricalEquivalences_rev.{u, max (u + 1) w} hb' hC',
      (isSmallKappaContinuous_iff_of_homotopic_equivalences ha hb hab.symm κ).1 hCont',
      (preservesSmallLimitDiagrams_iff_of_areEquivalentFunctors hEqG).1 hLim'⟩

private theorem range_prLKappa_le_prRKappa (κ : Cardinal.{u}) :
    Subcomplex.range
      (opFunctor.map (Subcomplex.homOfLE (prLKappa_le_prLAt.{u, max (u + 1) w} κ)) ≫
        prLOppositeRawClassifier.{u, w}) ≤
      prRKappa.{u, max (u + 1) w} κ := by
  apply prRKappa_isEdgeDetermined.{u, max (u + 1) w} κ
  intro e'
  let jL := Subcomplex.homOfLE (prLKappa_le_prLAt.{u, max (u + 1) w} κ)
  let eK : (Δ[1] : SSet.{max (u + 1) w + 1}) ⟶
      (prLKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1}) :=
    localOppositeEdge e' ≫ (opFunctorCompOpFunctorIso.app _).hom
  let eL := eK ≫ jL
  have he' : localOppositeEdge eL = e' ≫ opFunctor.map jL := by
    have h1 : localOppositeEdge (localOppositeEdge e') ≫
        opFunctor.map (opFunctorCompOpFunctorIso.app _).hom = e' := by
      rw [localOppositeEdge_involutive]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    have h2 : localOppositeEdge eL =
        (localOppositeEdge (localOppositeEdge e') ≫
          opFunctor.map (opFunctorCompOpFunctorIso.app _).hom) ≫ opFunctor.map jL := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [h2, h1]
  have hMemL : SSet.yonedaEquiv (eL ≫ prLAt.{u, max (u + 1) w}.ι) ∈
      (prLKappa.{u, max (u + 1) w} κ).obj (op ⦋1⦌) := by
    have hComp : eL ≫ prLAt.{u, max (u + 1) w}.ι = eK ≫ (prLKappa.{u, max (u + 1) w} κ).ι := by
      dsimp only [eL, jL]; rw [Category.assoc, Subcomplex.homOfLE_ι]
    rw [hComp, SSet.yonedaEquiv_comp]; exact (SSet.yonedaEquiv eK).property
  have hMemR := (mem_prLKappa_one_iff_prLAtDuality.{u, w} κ eL).1 hMemL
  have hSimp : (((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (eL ≫ prLAtDuality.{u, w})) ≫
      (opFunctorCompOpFunctorIso.app _).hom) ≫ prRAt.{u, max (u + 1) w}.ι =
      e' ≫ opFunctor.map jL ≫ prLOppositeRawClassifier.{u, w} := by
    have h1 : ((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (eL ≫ prLAtDuality.{u, w})) ≫
        (opFunctorCompOpFunctorIso.app _).hom =
        localOppositeEdge eL ≫ prLOppositeLiftedClassifier.{u, w} := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [h1, Category.assoc, show prLOppositeLiftedClassifier.{u, w} ≫ _ = _ from
      Subcomplex.lift_ι _ _, he', Category.assoc]
  rw [hSimp] at hMemR
  exact subcomplex_range_le_of_yonedaEquiv_mem hMemR

/-- **HTT Notation 5.5.7.7 (restricted forward duality `Pr^L_κ ⟶ (Pr^R_κ)^op` at ambient universe
`max (u + 1) w`).** -/
def prLKappaDuality (κ : Cardinal.{u}) :
    (prLKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1}) ⟶
      (prRKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1}).op :=
  (opFunctorCompOpFunctorIso.app
      (prLKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1})).inv ≫
    opFunctor.map (Subcomplex.lift
      (opFunctor.map (Subcomplex.homOfLE (prLKappa_le_prLAt.{u, max (u + 1) w} κ)) ≫
        prLOppositeRawClassifier.{u, w})
      (range_prLKappa_le_prRKappa.{u, w} κ))

private theorem prLKappaDuality_comp_inclusion (κ : Cardinal.{u}) :
    prLKappaDuality.{u, w} κ ≫
        opFunctor.map (Subcomplex.homOfLE (prRKappa_le_prR.{u, max (u + 1) w} κ)) =
      Subcomplex.homOfLE (prLKappa_le_prLAt.{u, max (u + 1) w} κ) ≫ prLAtDuality.{u, w} := by
  have hSub : Subcomplex.lift
        (opFunctor.map (Subcomplex.homOfLE (prLKappa_le_prLAt.{u, max (u + 1) w} κ)) ≫
          prLOppositeRawClassifier.{u, w})
        (range_prLKappa_le_prRKappa.{u, w} κ) ≫
      Subcomplex.homOfLE (prRKappa_le_prR.{u, max (u + 1) w} κ) =
      opFunctor.map (Subcomplex.homOfLE (prLKappa_le_prLAt.{u, max (u + 1) w} κ)) ≫
        prLOppositeLiftedClassifier.{u, w} := by
    apply (cancel_mono prRAt.{u, max (u + 1) w}.ι).1
    rw [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι, Category.assoc,
      prLOppositeLiftedClassifier, Subcomplex.lift_ι]
  dsimp only [prLKappaDuality, prLAtDuality]
  rw [Category.assoc, ← Functor.map_comp, hSub]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem range_prRKappa_le_prLKappa (κ : Cardinal.{u}) :
    Subcomplex.range
      (opFunctor.map (Subcomplex.homOfLE (prRKappa_le_prR.{u, max (u + 1) w} κ)) ≫
        prRCocartesianRawClassifier.{u, w}) ≤
      prLKappa.{u, max (u + 1) w} κ := by
  apply prLKappa_isEdgeDetermined.{u, max (u + 1) w} κ
  intro e
  let jR := Subcomplex.homOfLE (prRKappa_le_prR.{u, max (u + 1) w} κ)
  let e' : (Δ[1] : SSet.{max (u + 1) w + 1}) ⟶
      (prRKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1}) :=
    localOppositeEdge e ≫ (opFunctorCompOpFunctorIso.app _).hom
  obtain ⟨D, C, G, hG⟩ := exists_catInfinityEdgeOf_any ((e' ≫ jR) ≫ prRAt.{u, max (u + 1) w}.ι)
  obtain ⟨C', D', F', hF'⟩ := exists_catInfinityEdgeOf_any
    ((e ≫ opFunctor.map jR) ≫ prRCocartesianRawClassifier.{u, w})
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : C'.1.Quasicategory := C'.2
  let : D'.1.Quasicategory := D'.2
  have hMemG : SSet.yonedaEquiv (catInfinityEdgeOf G) ∈
      (prRKappa.{u, max (u + 1) w} κ).obj (op ⦋1⦌) := by
    rw [← hG, Category.assoc, Subcomplex.homOfLE_ι, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv e').property
  have hGT := (mem_prRKappa_edgeEquiv_symm_iff.{u, max (u + 1) w} κ G).1 hMemG
  obtain ⟨F, hAdj⟩ :=
    (PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient
      G hGT.1.1 hGT.2.1.1).2
      ⟨⟨κ, hGT.2.2.1⟩, (preservesSmallLimits_iff_preservesSmallLimitDiagrams G).2 hGT.2.2.2⟩
  have hMemF : SSet.yonedaEquiv (catInfinityEdgeOf F) ∈
      (prLKappa.{u, max (u + 1) w} κ).obj (op ⦋1⦌) :=
    (IsQuasicategoryLeftAdjoint.mem_prLKappa_iff_mem_prRKappa.{u, max (u + 1) w} hAdj κ).2 hMemG
  have hFT := (mem_prLKappa_edgeEquiv_symm_iff.{u, max (u + 1) w} κ F).1 hMemF
  have he'Eq : localOppositeEdge (e ≫ opFunctor.map jR) ≫
      (opFunctorCompOpFunctorIso.app _).hom = e' ≫ jR := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  have hEqF : AreEquivalentFunctors F' F :=
    prRCocartesianRawClassifier_edge_leftAdjoint_equivalent.{u, w} (e ≫ opFunctor.map jR)
      (by rwa [he'Eq]) hAdj hF'
  obtain ⟨a, b, ha, hb, -⟩ := id hEqF
  have hMemF' : SSet.yonedaEquiv (catInfinityEdgeOf F') ∈
      (prLKappa.{u, max (u + 1) w} κ).obj (op ⦋1⦌) :=
    (mem_prLKappa_edgeEquiv_symm_iff.{u, max (u + 1) w} κ F').2
      ⟨isKappaCompactlyGenerated_of_categoricalEquivalences_rev.{u, max (u + 1) w} ha hFT.1,
        isKappaCompactlyGenerated_of_categoricalEquivalences_rev.{u, max (u + 1) w} hb hFT.2.1,
        (hEqF.preservesSmallColimits_iff.{u}).2 hFT.2.2.1,
        preservesKappaCompact_of_areEquivalentFunctors.{u, max (u + 1) w} hEqF hFT.2.2.2⟩
  rw [← hF', Category.assoc] at hMemF'
  exact subcomplex_range_le_of_yonedaEquiv_mem hMemF'

/-- **HTT Notation 5.5.7.7 (restricted inverse duality `(Pr^R_κ)^op ⟶ Pr^L_κ` at ambient universe
`max (u + 1) w`).** -/
def prRKappaDuality (κ : Cardinal.{u}) :
    (prRKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1}).op ⟶
      (prLKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1}) :=
  Subcomplex.lift
    (opFunctor.map (Subcomplex.homOfLE (prRKappa_le_prR.{u, max (u + 1) w} κ)) ≫
      prRCocartesianRawClassifier.{u, w})
    (range_prRKappa_le_prLKappa.{u, w} κ)

private theorem prRKappaDuality_comp_inclusion (κ : Cardinal.{u}) :
    prRKappaDuality.{u, w} κ ≫ Subcomplex.homOfLE (prLKappa_le_prLAt.{u, max (u + 1) w} κ) =
      opFunctor.map (Subcomplex.homOfLE (prRKappa_le_prR.{u, max (u + 1) w} κ)) ≫
        prRAtDuality.{u, w} := by
  apply (cancel_mono prLAt.{u, max (u + 1) w}.ι).1
  rw [Category.assoc, Subcomplex.homOfLE_ι, prRKappaDuality, Subcomplex.lift_ι,
    Category.assoc, prRAtDuality, Subcomplex.lift_ι]

/-- `prLKappaDuality κ ≫ prRKappaDuality κ` is homotopic to the identity of `prLKappa κ`. -/
theorem areHomotopic_prLKappaDuality_comp_prRKappaDuality (κ : Cardinal.{u}) :
    AreHomotopic (prLKappaDuality.{u, w} κ ≫ prRKappaDuality.{u, w} κ)
      (𝟙 (prLKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1})) := by
  apply areHomotopic_of_comp_prLKappa_ι κ
  let jL := Subcomplex.homOfLE (prLKappa_le_prLAt.{u, max (u + 1) w} κ)
  let jR := Subcomplex.homOfLE (prRKappa_le_prR.{u, max (u + 1) w} κ)
  have hLhs : (prLKappaDuality.{u, w} κ ≫ prRKappaDuality.{u, w} κ) ≫
      (prLKappa.{u, max (u + 1) w} κ).ι =
      (jL ≫ (prLAtDuality.{u, w} ≫ prRAtDuality.{u, w})) ≫ prLAt.{u, max (u + 1) w}.ι := by
    calc (prLKappaDuality.{u, w} κ ≫ prRKappaDuality.{u, w} κ) ≫
          (prLKappa.{u, max (u + 1) w} κ).ι
        = prLKappaDuality.{u, w} κ ≫ (prRKappaDuality.{u, w} κ ≫ jL) ≫
            prLAt.{u, max (u + 1) w}.ι := by
          rw [Category.assoc, Category.assoc, Subcomplex.homOfLE_ι]
      _ = (prLKappaDuality.{u, w} κ ≫ opFunctor.map jR) ≫ prRAtDuality.{u, w} ≫
            prLAt.{u, max (u + 1) w}.ι := by
          rw [prRKappaDuality_comp_inclusion, Category.assoc, Category.assoc]
      _ = (jL ≫ (prLAtDuality.{u, w} ≫ prRAtDuality.{u, w})) ≫
            prLAt.{u, max (u + 1) w}.ι := by
          rw [prLKappaDuality_comp_inclusion]
          dsimp only [jL]
          simp only [Category.assoc]
  have hRhs : 𝟙 _ ≫ (prLKappa.{u, max (u + 1) w} κ).ι =
      (jL ≫ 𝟙 _) ≫ prLAt.{u, max (u + 1) w}.ι := by
    rw [Category.id_comp, Category.comp_id, Subcomplex.homOfLE_ι]
  rw [hLhs, hRhs]
  exact (areHomotopic_prLAtDuality_comp_prRAtDuality.{u, w}.comp_left jL).comp_right _

/-- `prRKappaDuality κ ≫ prLKappaDuality κ` is homotopic to the identity of `(prRKappa κ)^op`. -/
theorem areHomotopic_prRKappaDuality_comp_prLKappaDuality (κ : Cardinal.{u}) :
    AreHomotopic (prRKappaDuality.{u, w} κ ≫ prLKappaDuality.{u, w} κ)
      (𝟙 (prRKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1}).op) := by
  let S_RK := (prRKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1})
  let : S_RK.Quasicategory := quasicategory_prRKappa.{u, max (u + 1) w} κ
  let : S_RK.op.Quasicategory := quasicategory_op
  let : catInfinity.{max (u + 1) w}.op.Quasicategory := quasicategory_op
  let jR := Subcomplex.homOfLE (prRKappa_le_prR.{u, max (u + 1) w} κ)
  have h1 : AreHomotopic
      ((prRKappaDuality.{u, w} κ ≫ prLKappaDuality.{u, w} κ) ≫
        opFunctor.map (prRKappa.{u, max (u + 1) w} κ).ι)
      (𝟙 S_RK.op ≫ opFunctor.map (prRKappa.{u, max (u + 1) w} κ).ι) := by
    have hLhs : (prRKappaDuality.{u, w} κ ≫ prLKappaDuality.{u, w} κ) ≫
        opFunctor.map (prRKappa.{u, max (u + 1) w} κ).ι =
        (opFunctor.map jR ≫ (prRAtDuality.{u, w} ≫ prLAtDuality.{u, w})) ≫
          opFunctor.map prRAt.{u, max (u + 1) w}.ι := by
      have hSub : opFunctor.map (prRKappa.{u, max (u + 1) w} κ).ι =
          opFunctor.map jR ≫ opFunctor.map prRAt.{u, max (u + 1) w}.ι := by
        rw [← Functor.map_comp, Subcomplex.homOfLE_ι]
      rw [hSub, ← Category.assoc (prRKappaDuality.{u, w} κ ≫ prLKappaDuality.{u, w} κ),
        Category.assoc (prRKappaDuality.{u, w} κ), prLKappaDuality_comp_inclusion,
        ← Category.assoc (prRKappaDuality.{u, w} κ), prRKappaDuality_comp_inclusion,
        Category.assoc (opFunctor.map jR)]
    have hRhs : 𝟙 S_RK.op ≫ opFunctor.map (prRKappa.{u, max (u + 1) w} κ).ι =
        (opFunctor.map jR ≫ 𝟙 _) ≫ opFunctor.map prRAt.{u, max (u + 1) w}.ι := by
      rw [Category.id_comp, Category.comp_id, ← Functor.map_comp, Subcomplex.homOfLE_ι]
    rw [hLhs, hRhs]
    exact (areHomotopic_prRAtDuality_comp_prLAtDuality.{u, w}.comp_left (opFunctor.map jR)).comp_right _
  let f := prRKappaDuality.{u, w} κ ≫ prLKappaDuality.{u, w} κ
  let g := 𝟙 S_RK.op
  let f' : S_RK.op.op ⟶ S_RK := opFunctor.map f ≫ (opFunctorCompOpFunctorIso.app S_RK).hom
  let g' : S_RK.op.op ⟶ S_RK := opFunctor.map g ≫ (opFunctorCompOpFunctorIso.app S_RK).hom
  have hNat (k : S_RK.op ⟶ S_RK.op) :
      (opFunctor.map k ≫ (opFunctorCompOpFunctorIso.app S_RK).hom) ≫
          (prRKappa.{u, max (u + 1) w} κ).ι =
        opFunctor.map (k ≫ opFunctor.map (prRKappa.{u, max (u + 1) w} κ).ι) ≫
          (opFunctorCompOpFunctorIso.app catInfinity.{max (u + 1) w}).hom := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  have h2 : AreHomotopic (f' ≫ (prRKappa.{u, max (u + 1) w} κ).ι)
      (g' ≫ (prRKappa.{u, max (u + 1) w} κ).ι) := by
    rw [hNat f, hNat g]
    exact h1.op.comp_right _
  have h3 : AreHomotopic f' g' := areHomotopic_of_comp_prRKappa_ι κ h2
  have hBack (k : S_RK.op ⟶ S_RK.op) :
      (opFunctorCompOpFunctorIso.app S_RK.op).inv ≫
        opFunctor.map (opFunctor.map k ≫ (opFunctorCompOpFunctorIso.app S_RK).hom) = k := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  have h4 := h3.op.comp_left (opFunctorCompOpFunctorIso.app S_RK.op).inv
  rwa [hBack f, hBack g] at h4

/-- **HTT Notation 5.5.7.7 (`Pr^L_κ ≃ (Pr^R_κ)^op` at ambient universe `max (u + 1) w`).**
`prLKappaDuality κ` is a categorical equivalence of quasicategories. -/
theorem categoricalEquivalences_prLKappaDuality (κ : Cardinal.{u}) :
    SSet.categoricalEquivalences (prLKappaDuality.{u, w} κ) := by
  let : (prLKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1}).Quasicategory :=
    quasicategory_prLKappa.{u, max (u + 1) w} κ
  let : (prRKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1}).Quasicategory :=
    quasicategory_prRKappa.{u, max (u + 1) w} κ
  let : (prRKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1}).op.Quasicategory :=
    quasicategory_op
  exact (SSet.categoricalEquivalences_iff_exists_inverse (prLKappaDuality.{u, w} κ)).2
    ⟨prRKappaDuality.{u, w} κ,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        (areHomotopic_prLKappaDuality_comp_prRKappaDuality.{u, w} κ),
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        (areHomotopic_prRKappaDuality_comp_prLKappaDuality.{u, w} κ)⟩

/-- `prRKappaDuality κ` is a categorical equivalence of quasicategories `(Pr^R_κ)^op ≃ Pr^L_κ`. -/
theorem categoricalEquivalences_prRKappaDuality (κ : Cardinal.{u}) :
    SSet.categoricalEquivalences (prRKappaDuality.{u, w} κ) := by
  let : (prLKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1}).Quasicategory :=
    quasicategory_prLKappa.{u, max (u + 1) w} κ
  let : (prRKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1}).Quasicategory :=
    quasicategory_prRKappa.{u, max (u + 1) w} κ
  let : (prRKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1}).op.Quasicategory :=
    quasicategory_op
  exact (SSet.categoricalEquivalences_iff_exists_inverse (prRKappaDuality.{u, w} κ)).2
    ⟨prLKappaDuality.{u, w} κ,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        (areHomotopic_prRKappaDuality_comp_prLKappaDuality.{u, w} κ),
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        (areHomotopic_prLKappaDuality_comp_prRKappaDuality.{u, w} κ)⟩

/-- On every edge `eK : Δ[1] ⟶ prLKappa κ` representing `F : C.1 ⟶ D.1` with right adjoint
`G : D.1 ⟶ C.1`, the opposite edge carried by `prLKappaDuality κ` into `prRKappa κ` represents a
functor `G'` equivalent to `G`. -/
theorem prLKappaDuality_edge_rightAdjoint_equivalent (κ : Cardinal.{u})
    (eK : (Δ[1] : SSet.{max (u + 1) w + 1}) ⟶
      (prLKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1}))
    {C D C' D' : SmallQuasicategory.{max (u + 1) w}}
    {F : C.1 ⟶ D.1} {G : D.1 ⟶ C.1} {G' : D'.1 ⟶ C'.1}
    (hF : eK ≫ (prLKappa.{u, max (u + 1) w} κ).ι = catInfinityEdgeOf F)
    (hAdj : IsQuasicategoryLeftAdjoint F G)
    (hG' : (((stdSimplex.opIso ⦋1⦌).inv ≫
        opFunctor.map (eK ≫ prLKappaDuality.{u, w} κ)) ≫
      (opFunctorCompOpFunctorIso.app
        (prRKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1})).hom) ≫
        (prRKappa.{u, max (u + 1) w} κ).ι = catInfinityEdgeOf G') :
    AreEquivalentFunctors G' G := by
  let jL := Subcomplex.homOfLE (prLKappa_le_prLAt.{u, max (u + 1) w} κ)
  let jR := Subcomplex.homOfLE (prRKappa_le_prR.{u, max (u + 1) w} κ)
  have hFL : (eK ≫ jL) ≫ prLAt.{u, max (u + 1) w}.ι = catInfinityEdgeOf F := by
    rw [Category.assoc, Subcomplex.homOfLE_ι, hF]
  have hG'L : (((stdSimplex.opIso ⦋1⦌).inv ≫
        opFunctor.map ((eK ≫ jL) ≫ prLAtDuality.{u, w})) ≫
      (opFunctorCompOpFunctorIso.app
        (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})).hom) ≫
        prRAt.{u, max (u + 1) w}.ι = catInfinityEdgeOf G' := by
    have hIncl : (eK ≫ jL) ≫ prLAtDuality.{u, w} =
        eK ≫ prLKappaDuality.{u, w} κ ≫ opFunctor.map jR := by
      rw [Category.assoc, ← prLKappaDuality_comp_inclusion.{u, w} κ]
    rw [hIncl, ← Category.assoc eK]
    have hNat : opFunctor.map ((eK ≫ prLKappaDuality.{u, w} κ) ≫ opFunctor.map jR) ≫
        (opFunctorCompOpFunctorIso.app
          (prRAt.{u, max (u + 1) w} : SSet.{max (u + 1) w + 1})).hom =
        (opFunctor.map (eK ≫ prLKappaDuality.{u, w} κ) ≫
          (opFunctorCompOpFunctorIso.app
            (prRKappa.{u, max (u + 1) w} κ : SSet.{max (u + 1) w + 1})).hom) ≫ jR := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    rw [Category.assoc (stdSimplex.opIso ⦋1⦌).inv, hNat, ← Category.assoc (stdSimplex.opIso ⦋1⦌).inv,
      Category.assoc _ jR, Subcomplex.homOfLE_ι, ← Category.assoc (stdSimplex.opIso ⦋1⦌).inv, hG']
  exact prLAtDuality_edge_rightAdjoint_equivalent (eK ≫ jL) hFL hAdj hG'L

private theorem areHomotopic_prLAtDuality_prLToPrROp :
    AreHomotopic prLAtDuality.{u, u + 1} prLToPrROp.{u} := by
  let S_L := (prL.{u} : SSet.{u + 2})
  let S_R := (prR.{u} : SSet.{u + 2})
  let : S_L.Quasicategory := quasicategory_prLAt.{u, u + 1}
  let : S_R.Quasicategory := quasicategory_prRAt.{u, u + 1}
  let : S_R.op.Quasicategory := quasicategory_op
  apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
  have hRel : PrLPrRRelated (𝟙 S_L) prLOppositeLiftedClassifier.{u, u + 1} := by
    refine ⟨_, prLUniversalProjection.{u, u + 1}, ?_, ?_⟩
    · simpa only [Category.id_comp] using
        classifiesLargeCocartesianFibration_universal (prL.{u}.ι)
    · have hEq : prLAtDuality.{u, u + 1} ≫ prRAtOppositeInclusion.{u, u + 1} =
          oppositeOfClassifier (prLOppositeLiftedClassifier.{u, u + 1} ≫ prR.{u}.ι) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      exact hEq ▸ classifiesLargeCartesian_prLAtDuality.{u, u + 1}
  have hBijR : prLToPrRBijection S_L (SSet.functionSpaceIsoClass (𝟙 S_L)) =
      SSet.functionSpaceIsoClass prLOppositeLiftedClassifier.{u, u + 1} :=
    (prLToPrRBijection_eq_iff (𝟙 S_L) prLOppositeLiftedClassifier.{u, u + 1}).2 hRel
  have hBijOp : prLToPrROpBijection S_L (SSet.functionSpaceIsoClass (𝟙 S_L)) =
      SSet.functionSpaceIsoClass prLAtDuality.{u, u + 1} :=
    (prLToPrROpBijection_apply (SSet.functionSpaceIsoClass (𝟙 S_L))).trans
      ((congrArg (opFunctorIsoClassesEquiv S_L S_R) hBijR).trans
        (opFunctorIsoClassesEquiv_apply prLOppositeLiftedClassifier.{u, u + 1}))
  have hSpec : prLToPrROpBijection S_L (SSet.functionSpaceIsoClass (𝟙 S_L)) =
      SSet.functionSpaceIsoClass prLToPrROp.{u} := by
    simpa only [Category.id_comp] using prLToPrROpBijection_eq_postcomp (𝟙 S_L)
  exact hBijOp.symm.trans hSpec

private theorem areHomotopic_prRAtDuality_prROpToPrL :
    AreHomotopic prRAtDuality.{u, u + 1} prROpToPrL.{u} := by
  let S_L := (prL.{u} : SSet.{u + 2})
  let S_R := (prR.{u} : SSet.{u + 2})
  let : S_L.Quasicategory := quasicategory_prLAt.{u, u + 1}
  let : S_R.Quasicategory := quasicategory_prRAt.{u, u + 1}
  let : S_R.op.Quasicategory := quasicategory_op
  have h1 : AreHomotopic prRAtDuality.{u, u + 1}
      (prRAtDuality.{u, u + 1} ≫ (prLToPrROp.{u} ≫ prROpToPrL.{u})) := by
    simpa only [Category.comp_id] using
      prLToPrROp_comp_prROpToPrL.{u}.symm.comp_left prRAtDuality.{u, u + 1}
  have h2 : AreHomotopic (prRAtDuality.{u, u + 1} ≫ (prLToPrROp.{u} ≫ prROpToPrL.{u}))
      ((prRAtDuality.{u, u + 1} ≫ prLAtDuality.{u, u + 1}) ≫ prROpToPrL.{u}) := by
    simpa only [Category.assoc] using
      ((areHomotopic_prLAtDuality_prLToPrROp.{u}.symm.comp_left
        prRAtDuality.{u, u + 1}).comp_right prROpToPrL.{u})
  have h3 : AreHomotopic ((prRAtDuality.{u, u + 1} ≫ prLAtDuality.{u, u + 1}) ≫
        prROpToPrL.{u}) prROpToPrL.{u} := by
    simpa only [Category.id_comp] using
      areHomotopic_prRAtDuality_comp_prLAtDuality.{u, u + 1}.comp_right prROpToPrL.{u}
  exact h1.trans (h2.trans h3)

/-- On every edge `eL : Δ[1] ⟶ prL` representing a colimit-preserving functor `F : C.1 ⟶ D.1`
with right adjoint `G : D.1 ⟶ C.1`, the opposite edge carried by `prLToPrROp` into `prR` represents
a functor `G'` equivalent to `G`. -/
theorem prLToPrROp_edge_rightAdjoint_equivalent
    (eL : (Δ[1] : SSet.{u + 2}) ⟶ (prL.{u} : SSet.{u + 2}))
    {C D C' D' : SmallQuasicategory.{u + 1}}
    {F : C.1 ⟶ D.1} {G : D.1 ⟶ C.1} {G' : D'.1 ⟶ C'.1}
    (hF : eL ≫ prL.{u}.ι = catInfinityEdgeOf F)
    (hAdj : IsQuasicategoryLeftAdjoint F G)
    (hG' : (((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (eL ≫ prLToPrROp.{u})) ≫
      (opFunctorCompOpFunctorIso.app (prR.{u} : SSet.{u + 2})).hom) ≫
        prR.{u}.ι = catInfinityEdgeOf G') :
    AreEquivalentFunctors G' G := by
  let : (prR.{u} : SSet.{u + 2}).Quasicategory := quasicategory_prRAt.{u, u + 1}
  let : (prR.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let eR₀ := (((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (eL ≫ prLAtDuality.{u, u + 1})) ≫
    (opFunctorCompOpFunctorIso.app (prR.{u} : SSet.{u + 2})).hom) ≫ prR.{u}.ι
  obtain ⟨D'', C'', G'', hG''⟩ := exists_catInfinityEdgeOf_any eR₀
  have hHomOp : AreHomotopic (eL ≫ prLToPrROp.{u}) (eL ≫ prLAtDuality.{u, u + 1}) :=
    areHomotopic_prLAtDuality_prLToPrROp.{u}.symm.comp_left eL
  have hHomEdge : AreHomotopic (catInfinityEdgeOf G') (catInfinityEdgeOf G'') := by
    rw [← hG', ← hG'']
    exact (((hHomOp.op.comp_left (stdSimplex.opIso ⦋1⦌).inv).comp_right
      (opFunctorCompOpFunctorIso.app (prR.{u} : SSet.{u + 2})).hom).comp_right prR.{u}.ι)
  exact (AreEquivalentFunctors.of_catInfinityEdgeOf_areHomotopic hHomEdge).trans
    (prLAtDuality_edge_rightAdjoint_equivalent.{u, u + 1} eL hF hAdj hG'')

/-- On every edge `e : Δ[1] ⟶ (prR)^op` representing `G : D.1 ⟶ C.1` with left adjoint
`F : C.1 ⟶ D.1`, the edge carried by `prROpToPrL` into `prL` represents a functor `F'` equivalent
to `F`. -/
theorem prROpToPrL_edge_leftAdjoint_equivalent
    (e : (Δ[1] : SSet.{u + 2}) ⟶ (prR.{u} : SSet.{u + 2}).op)
    {C D C' D' : SmallQuasicategory.{u + 1}}
    {G : D.1 ⟶ C.1} {F : C.1 ⟶ D.1} {F' : C'.1 ⟶ D'.1}
    (hG : (((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map e) ≫
      (opFunctorCompOpFunctorIso.app (prR.{u} : SSet.{u + 2})).hom) ≫
        prR.{u}.ι = catInfinityEdgeOf G)
    (hAdj : IsQuasicategoryLeftAdjoint F G)
    (hF' : (e ≫ prROpToPrL.{u}) ≫ prL.{u}.ι = catInfinityEdgeOf F') :
    AreEquivalentFunctors F' F := by
  let : (prL.{u} : SSet.{u + 2}).Quasicategory := quasicategory_prLAt.{u, u + 1}
  obtain ⟨C'', D'', F'', hF''⟩ :=
    exists_catInfinityEdgeOf_any ((e ≫ prRAtDuality.{u, u + 1}) ≫ prL.{u}.ι)
  have hHomEdge : AreHomotopic (catInfinityEdgeOf F') (catInfinityEdgeOf F'') := by
    rw [← hF', ← hF'']
    exact (areHomotopic_prRAtDuality_prROpToPrL.{u}.symm.comp_left e).comp_right prL.{u}.ι
  exact (AreEquivalentFunctors.of_catInfinityEdgeOf_areHomotopic hHomEdge).trans
    (prRAtDuality_edge_leftAdjoint_equivalent.{u, u + 1} e hG hAdj hF'')

/-- On every vertex `x` of `prL`, `prLToPrROp` carries `x` to an opposite vertex whose underlying
quasicategory is categorically equivalent to that of `x`. -/
theorem prLToPrROp_vertex_categoricalEquivalence (x : (prL.{u} : SSet.{u + 2}) _⦋0⦌) :
    ∃ e : (catInfinity.vertexEquiv (opObjEquiv (prLToPrROp.{u}.app (op ⦋0⦌) x)).val).1 ⟶
        (catInfinity.vertexEquiv x.val).1,
      SSet.categoricalEquivalences e := by
  let C := catInfinity.vertexEquiv x.val
  let C' := catInfinity.vertexEquiv (opObjEquiv (prLToPrROp.{u}.app (op ⦋0⦌) x)).val
  let : C.1.Quasicategory := C.2
  let eL : (Δ[1] : SSet.{u + 2}) ⟶ (prL.{u} : SSet.{u + 2}) := SSet.const x
  have hConstL : eL ≫ prL.{u}.ι = SSet.const x.val := SSet.const_comp _ _
  have hCL (i : Fin 2) :
      catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ i ≫ (eL ≫ prL.{u}.ι))) = C := by
    rw [hConstL, SSet.comp_const, SSet.yonedaEquiv_const]
  obtain ⟨F, hF⟩ := exists_eq_catInfinityEdgeOf (eL ≫ prL.{u}.ι) (hCL 1) (hCL 0)
  have hMemF0 : SSet.yonedaEquiv (catInfinityEdgeOf F) ∈ prL.{u}.obj (op ⦋1⦌) := by
    rw [← hF, SSet.yonedaEquiv_comp]; exact (SSet.yonedaEquiv eL).property
  have hMemF := (mem_prLAt_edgeEquiv_symm_iff.{u, u + 1} F).1 hMemF0
  obtain ⟨G, hAdj⟩ :=
    (PresentableAdjointFunctor.exists_rightAdjoint_iff_preservesSmallColimits_inAmbient.{u, u + 1}
      F hMemF.1 hMemF.2.1).2 hMemF.2.2
  let eR := (((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (eL ≫ prLToPrROp.{u})) ≫
    (opFunctorCompOpFunctorIso.app (prR.{u} : SSet.{u + 2})).hom) ≫ prR.{u}.ι
  have heRConst : eR = SSet.const (opObjEquiv (prLToPrROp.{u}.app (op ⦋0⦌) x)).val := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
    have hNat := ConcreteCategory.congr_hom
      (prLToPrROp.{u}.naturality (SimplexCategory.const d.unop ⦋0⦌ 0).op) x
    exact congrArg Subtype.val (congrArg opObjEquiv hNat)
  have hCR (i : Fin 2) : catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ i ≫ eR)) = C' := by
    rw [heRConst, SSet.comp_const, SSet.yonedaEquiv_const]
  obtain ⟨G', hG'⟩ := exists_eq_catInfinityEdgeOf eR (hCR 1) (hCR 0)
  obtain ⟨a, -, ha, -⟩ := prLToPrROp_edge_rightAdjoint_equivalent eL hF hAdj hG'
  exact ⟨a, ha⟩

/-- Vertex reflection and preservation of `largePrLKappa κ` under `prLToPrROp`. -/
theorem mem_largePrLKappa_zero_iff_prLToPrROp (κ : Cardinal.{u})
    (x : (prL.{u} : SSet.{u + 2}) _⦋0⦌) :
    x.val ∈ (largePrLKappa.{u} κ).obj (op ⦋0⦌) ↔
      (opObjEquiv (prLToPrROp.{u}.app (op ⦋0⦌) x)).val ∈ (largePrRKappa.{u} κ).obj (op ⦋0⦌) := by
  rw [mem_prLKappa_zero_iff, mem_prRKappa_zero_iff]
  obtain ⟨e, he⟩ := prLToPrROp_vertex_categoricalEquivalence.{u} x
  let C := catInfinity.vertexEquiv x.val
  let C' := catInfinity.vertexEquiv (opObjEquiv (prLToPrROp.{u}.app (op ⦋0⦌) x)).val
  let : C.1.Quasicategory := C.2
  let : C'.1.Quasicategory := C'.2
  obtain ⟨e', he₁, he₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse e).1 he
  have he' : SSet.categoricalEquivalences e' :=
    (SSet.categoricalEquivalences_iff_exists_inverse e').2 ⟨e, he₂, he₁⟩
  exact ⟨fun h ↦ isKappaCompactlyGenerated_of_categoricalEquivalences_rev.{u, u + 1} he h,
    fun h ↦ isKappaCompactlyGenerated_of_categoricalEquivalences_rev.{u, u + 1} he' h⟩

/-- Edge reflection and preservation of `largePrLKappa κ` under `prLToPrROp` (via HTT Proposition
5.5.7.2): an edge of `prL` lies in `largePrLKappa κ` if and only if its opposite image under
`prLToPrROp` lies in `largePrRKappa κ`. -/
theorem mem_largePrLKappa_one_iff_prLToPrROp (κ : Cardinal.{u})
    (eL : (Δ[1] : SSet.{u + 2}) ⟶ (prL.{u} : SSet.{u + 2})) :
    SSet.yonedaEquiv (eL ≫ prL.{u}.ι) ∈ (largePrLKappa.{u} κ).obj (op ⦋1⦌) ↔
      SSet.yonedaEquiv
        ((((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (eL ≫ prLToPrROp.{u})) ≫
          (opFunctorCompOpFunctorIso.app (prR.{u} : SSet.{u + 2})).hom) ≫ prR.{u}.ι) ∈
        (largePrRKappa.{u} κ).obj (op ⦋1⦌) := by
  obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
      eL ≫ prL.{u}.ι = catInfinityEdgeOf F :=
    ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  let eR := (((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (eL ≫ prLToPrROp.{u})) ≫
    (opFunctorCompOpFunctorIso.app (prR.{u} : SSet.{u + 2})).hom) ≫ prR.{u}.ι
  obtain ⟨D', C', G', hG'⟩ : ∃ (D' C' : SmallQuasicategory.{u + 1}) (G' : D'.1 ⟶ C'.1),
      eR = catInfinityEdgeOf G' :=
    ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : C'.1.Quasicategory := C'.2
  let : D'.1.Quasicategory := D'.2
  have hMemF0 : SSet.yonedaEquiv (catInfinityEdgeOf F) ∈ prL.{u}.obj (op ⦋1⦌) := by
    rw [← hF, SSet.yonedaEquiv_comp]; exact (SSet.yonedaEquiv eL).property
  have hMemF := (mem_prLAt_edgeEquiv_symm_iff.{u, u + 1} F).1 hMemF0
  obtain ⟨G, hAdj⟩ :=
    (PresentableAdjointFunctor.exists_rightAdjoint_iff_preservesSmallColimits_inAmbient.{u, u + 1}
      F hMemF.1 hMemF.2.1).2 hMemF.2.2
  have hEqG : AreEquivalentFunctors G' G :=
    prLToPrROp_edge_rightAdjoint_equivalent eL hF hAdj hG'
  change SSet.yonedaEquiv (eL ≫ prL.{u}.ι) ∈ _ ↔ SSet.yonedaEquiv eR ∈ _
  rw [hF, hG']
  refine (IsQuasicategoryLeftAdjoint.mem_prLKappa_iff_mem_prRKappa.{u, u + 1} hAdj κ).trans
    ((mem_prRKappa_edgeEquiv_symm_iff.{u, u + 1} κ G).trans
      (Iff.trans ?_ (mem_prRKappa_edgeEquiv_symm_iff.{u, u + 1} κ G').symm))
  obtain ⟨a, b, ha, hb, hab⟩ := id hEqG
  obtain ⟨a', ha₁, ha₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse a).1 ha
  obtain ⟨b', hb₁, hb₂⟩ := (SSet.categoricalEquivalences_iff_exists_inverse b).1 hb
  have ha' : SSet.categoricalEquivalences a' :=
    (SSet.categoricalEquivalences_iff_exists_inverse a').2 ⟨a, ha₂, ha₁⟩
  have hb' : SSet.categoricalEquivalences b' :=
    (SSet.categoricalEquivalences_iff_exists_inverse b').2 ⟨b, hb₂, hb₁⟩
  constructor
  · rintro ⟨hD, hC, hCont, hLim⟩
    exact ⟨isKappaCompactlyGenerated_of_categoricalEquivalences_rev.{u, u + 1} ha hD,
      isKappaCompactlyGenerated_of_categoricalEquivalences_rev.{u, u + 1} hb hC,
      (isSmallKappaContinuous_iff_of_homotopic_equivalences ha hb hab.symm κ).2 hCont,
      (preservesSmallLimitDiagrams_iff_of_areEquivalentFunctors hEqG).2 hLim⟩
  · rintro ⟨hD', hC', hCont', hLim'⟩
    exact ⟨isKappaCompactlyGenerated_of_categoricalEquivalences_rev.{u, u + 1} ha' hD',
      isKappaCompactlyGenerated_of_categoricalEquivalences_rev.{u, u + 1} hb' hC',
      (isSmallKappaContinuous_iff_of_homotopic_equivalences ha hb hab.symm κ).1 hCont',
      (preservesSmallLimitDiagrams_iff_of_areEquivalentFunctors hEqG).1 hLim'⟩

private def prLToPrROpOppositeRaw (κ : Cardinal.{u}) :
    (largePrLKappa.{u} κ : SSet.{u + 2}).op ⟶ largeCatInfinity.{u} :=
  (opFunctor.map (Subcomplex.homOfLE (largePrLKappa_le_prL.{u} κ) ≫ prLToPrROp.{u}) ≫
    (opFunctorCompOpFunctorIso.app (prR.{u} : SSet.{u + 2})).hom) ≫ prR.{u}.ι

private theorem range_prLToPrROpOppositeRaw_le_largePrRKappa (κ : Cardinal.{u}) :
    Subcomplex.range (prLToPrROpOppositeRaw.{u} κ) ≤ largePrRKappa.{u} κ := by
  apply prRKappa_isEdgeDetermined.{u, u + 1} κ
  intro e'
  let jL := Subcomplex.homOfLE (largePrLKappa_le_prL.{u} κ)
  let eK : (Δ[1] : SSet.{u + 2}) ⟶ (largePrLKappa.{u} κ : SSet.{u + 2}) :=
    localOppositeEdge e' ≫ (opFunctorCompOpFunctorIso.app _).hom
  let eL := eK ≫ jL
  have hMemL : SSet.yonedaEquiv (eL ≫ prL.{u}.ι) ∈ (largePrLKappa.{u} κ).obj (op ⦋1⦌) := by
    have hComp : eL ≫ prL.{u}.ι = eK ≫ (largePrLKappa.{u} κ).ι := by
      dsimp only [eL, jL]; rw [Category.assoc, Subcomplex.homOfLE_ι]
    rw [hComp, SSet.yonedaEquiv_comp]; exact (SSet.yonedaEquiv eK).property
  have hMemR := (mem_largePrLKappa_one_iff_prLToPrROp.{u} κ eL).1 hMemL
  have hSimp : (((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (eL ≫ prLToPrROp.{u})) ≫
      (opFunctorCompOpFunctorIso.app (prR.{u} : SSet.{u + 2})).hom) ≫ prR.{u}.ι =
      e' ≫ prLToPrROpOppositeRaw.{u} κ := by
    have h1 : localOppositeEdge (localOppositeEdge e') ≫
        opFunctor.map (opFunctorCompOpFunctorIso.app _).hom = e' := by
      rw [localOppositeEdge_involutive]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
    have h2 : (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (eL ≫ prLToPrROp.{u}) =
        e' ≫ opFunctor.map (jL ≫ prLToPrROp.{u}) := by
      have hSub : (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (eL ≫ prLToPrROp.{u}) =
          (localOppositeEdge (localOppositeEdge e') ≫
            opFunctor.map (opFunctorCompOpFunctorIso.app _).hom) ≫
            opFunctor.map (jL ≫ prLToPrROp.{u}) := by
        dsimp only [eL, eK, localOppositeEdge]
        simp only [Functor.map_comp, Category.assoc]
      rw [hSub, h1]
    rw [h2]
    dsimp only [prLToPrROpOppositeRaw, jL]
    simp only [Category.assoc]
  rw [hSimp] at hMemR
  exact subcomplex_range_le_of_yonedaEquiv_mem hMemR

/-- **HTT Notation 5.5.7.7 (large restricted forward duality `Pr^L_κ ⟶ (Pr^R_κ)^op`).**
Literal subcomplex restriction of `prLToPrROp` (`HigherToposTheory.Chapter5.PresentableCategoriesDuality`). -/
def largePrLKappaDuality (κ : Cardinal.{u}) :
    (largePrLKappa.{u} κ : SSet.{u + 2}) ⟶ (largePrRKappa.{u} κ : SSet.{u + 2}).op :=
  (opFunctorCompOpFunctorIso.app (largePrLKappa.{u} κ : SSet.{u + 2})).inv ≫
    opFunctor.map (Subcomplex.lift (prLToPrROpOppositeRaw.{u} κ)
      (range_prLToPrROpOppositeRaw_le_largePrRKappa.{u} κ))

/-- `largePrLKappaDuality κ` restricts `prLToPrROp` strictly along the subcategory inclusions
`largePrLKappa κ ⊆ prL` and `largePrRKappa κ ⊆ prR`. -/
theorem largePrLKappaDuality_comp_inclusion (κ : Cardinal.{u}) :
    largePrLKappaDuality.{u} κ ≫ opFunctor.map (Subcomplex.homOfLE (largePrRKappa_le_prR.{u} κ)) =
      Subcomplex.homOfLE (largePrLKappa_le_prL.{u} κ) ≫ prLToPrROp.{u} := by
  have hSub : Subcomplex.lift (prLToPrROpOppositeRaw.{u} κ)
        (range_prLToPrROpOppositeRaw_le_largePrRKappa.{u} κ) ≫
      Subcomplex.homOfLE (largePrRKappa_le_prR.{u} κ) =
      opFunctor.map (Subcomplex.homOfLE (largePrLKappa_le_prL.{u} κ) ≫ prLToPrROp.{u}) ≫
        (opFunctorCompOpFunctorIso.app (prR.{u} : SSet.{u + 2})).hom := by
    apply (cancel_mono prR.{u}.ι).1
    rw [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.lift_ι]
    rfl
  dsimp only [largePrLKappaDuality]
  rw [Category.assoc, ← Functor.map_comp, hSub]
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

private theorem range_prROpToPrL_le_largePrLKappa (κ : Cardinal.{u}) :
    Subcomplex.range
      ((opFunctor.map (Subcomplex.homOfLE (largePrRKappa_le_prR.{u} κ)) ≫ prROpToPrL.{u}) ≫
        prL.{u}.ι) ≤
      largePrLKappa.{u} κ := by
  apply prLKappa_isEdgeDetermined.{u, u + 1} κ
  intro e
  let jR := Subcomplex.homOfLE (largePrRKappa_le_prR.{u} κ)
  let e' : (Δ[1] : SSet.{u + 2}) ⟶ (largePrRKappa.{u} κ : SSet.{u + 2}) :=
    localOppositeEdge e ≫ (opFunctorCompOpFunctorIso.app _).hom
  obtain ⟨D, C, G, hG⟩ := exists_catInfinityEdgeOf_any ((e' ≫ jR) ≫ prR.{u}.ι)
  obtain ⟨C', D', F', hF'⟩ := exists_catInfinityEdgeOf_any
    (((e ≫ opFunctor.map jR) ≫ prROpToPrL.{u}) ≫ prL.{u}.ι)
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : C'.1.Quasicategory := C'.2
  let : D'.1.Quasicategory := D'.2
  have hMemG : SSet.yonedaEquiv (catInfinityEdgeOf G) ∈ (largePrRKappa.{u} κ).obj (op ⦋1⦌) := by
    rw [← hG, Category.assoc, Subcomplex.homOfLE_ι, SSet.yonedaEquiv_comp]
    exact (SSet.yonedaEquiv e').property
  have hGT := (mem_prRKappa_edgeEquiv_symm_iff.{u, u + 1} κ G).1 hMemG
  obtain ⟨F, hAdj⟩ :=
    (PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{u, u + 1}
      G hGT.1.1 hGT.2.1.1).2
      ⟨⟨κ, hGT.2.2.1⟩, (preservesSmallLimits_iff_preservesSmallLimitDiagrams G).2 hGT.2.2.2⟩
  have hMemF : SSet.yonedaEquiv (catInfinityEdgeOf F) ∈ (largePrLKappa.{u} κ).obj (op ⦋1⦌) :=
    (IsQuasicategoryLeftAdjoint.mem_prLKappa_iff_mem_prRKappa.{u, u + 1} hAdj κ).2 hMemG
  have hFT := (mem_prLKappa_edgeEquiv_symm_iff.{u, u + 1} κ F).1 hMemF
  have he'Eq : (((stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (e ≫ opFunctor.map jR)) ≫
      (opFunctorCompOpFunctorIso.app (prR.{u} : SSet.{u + 2})).hom) = e' ≫ jR := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  have hEqF : AreEquivalentFunctors F' F :=
    prROpToPrL_edge_leftAdjoint_equivalent.{u} (e ≫ opFunctor.map jR)
      (by rwa [he'Eq]) hAdj hF'
  obtain ⟨a, b, ha, hb, -⟩ := id hEqF
  have hMemF' : SSet.yonedaEquiv (catInfinityEdgeOf F') ∈ (largePrLKappa.{u} κ).obj (op ⦋1⦌) :=
    (mem_prLKappa_edgeEquiv_symm_iff.{u, u + 1} κ F').2
      ⟨isKappaCompactlyGenerated_of_categoricalEquivalences_rev.{u, u + 1} ha hFT.1,
        isKappaCompactlyGenerated_of_categoricalEquivalences_rev.{u, u + 1} hb hFT.2.1,
        (hEqF.preservesSmallColimits_iff.{u}).2 hFT.2.2.1,
        preservesKappaCompact_of_areEquivalentFunctors.{u, u + 1} hEqF hFT.2.2.2⟩
  have hAssoc : e ≫ ((opFunctor.map jR ≫ prROpToPrL.{u}) ≫ prL.{u}.ι) =
      ((e ≫ opFunctor.map jR) ≫ prROpToPrL.{u}) ≫ prL.{u}.ι := by
    simp only [Category.assoc]
  rw [← hF', ← hAssoc] at hMemF'
  exact subcomplex_range_le_of_yonedaEquiv_mem hMemF'

/-- **HTT Notation 5.5.7.7 (large restricted inverse duality `(Pr^R_κ)^op ⟶ Pr^L_κ`).**
Literal subcomplex restriction of `prROpToPrL` (`HigherToposTheory.Chapter5.PresentableCategoriesDuality`). -/
def largePrRKappaDuality (κ : Cardinal.{u}) :
    (largePrRKappa.{u} κ : SSet.{u + 2}).op ⟶ (largePrLKappa.{u} κ : SSet.{u + 2}) :=
  Subcomplex.lift
    ((opFunctor.map (Subcomplex.homOfLE (largePrRKappa_le_prR.{u} κ)) ≫ prROpToPrL.{u}) ≫
      prL.{u}.ι)
    (range_prROpToPrL_le_largePrLKappa.{u} κ)

/-- `largePrRKappaDuality κ` restricts `prROpToPrL` strictly along the subcategory inclusions
`(largePrRKappa κ)^op ⊆ (prR)^op` and `largePrLKappa κ ⊆ prL`. -/
theorem largePrRKappaDuality_comp_inclusion (κ : Cardinal.{u}) :
    largePrRKappaDuality.{u} κ ≫ Subcomplex.homOfLE (largePrLKappa_le_prL.{u} κ) =
      opFunctor.map (Subcomplex.homOfLE (largePrRKappa_le_prR.{u} κ)) ≫ prROpToPrL.{u} := by
  apply (cancel_mono prL.{u}.ι).1
  rw [Category.assoc, Subcomplex.homOfLE_ι, largePrRKappaDuality, Subcomplex.lift_ι]

theorem areHomotopic_largePrLKappaDuality_comp_largePrRKappaDuality (κ : Cardinal.{u}) :
    AreHomotopic (largePrLKappaDuality.{u} κ ≫ largePrRKappaDuality.{u} κ)
      (𝟙 (largePrLKappa.{u} κ : SSet.{u + 2})) := by
  apply areHomotopic_of_comp_prLKappa_ι.{u, u + 1} κ
  let jL := Subcomplex.homOfLE (largePrLKappa_le_prL.{u} κ)
  let jR := Subcomplex.homOfLE (largePrRKappa_le_prR.{u} κ)
  have hLhs : (largePrLKappaDuality.{u} κ ≫ largePrRKappaDuality.{u} κ) ≫
      (largePrLKappa.{u} κ).ι =
      (jL ≫ (prLToPrROp.{u} ≫ prROpToPrL.{u})) ≫ prL.{u}.ι := by
    calc (largePrLKappaDuality.{u} κ ≫ largePrRKappaDuality.{u} κ) ≫ (largePrLKappa.{u} κ).ι
        = largePrLKappaDuality.{u} κ ≫ (largePrRKappaDuality.{u} κ ≫ jL) ≫ prL.{u}.ι := by
          rw [Category.assoc, Category.assoc, Subcomplex.homOfLE_ι]
      _ = (largePrLKappaDuality.{u} κ ≫ opFunctor.map jR) ≫ prROpToPrL.{u} ≫ prL.{u}.ι := by
          rw [largePrRKappaDuality_comp_inclusion, Category.assoc, Category.assoc]
      _ = (jL ≫ (prLToPrROp.{u} ≫ prROpToPrL.{u})) ≫ prL.{u}.ι := by
          rw [largePrLKappaDuality_comp_inclusion]
          dsimp only [jL]
          simp only [Category.assoc]
  have hRhs : 𝟙 _ ≫ (largePrLKappa.{u} κ).ι = (jL ≫ 𝟙 _) ≫ prL.{u}.ι := by
    rw [Category.id_comp, Category.comp_id, Subcomplex.homOfLE_ι]
  rw [hLhs, hRhs]
  exact (prLToPrROp_comp_prROpToPrL.{u}.comp_left jL).comp_right _

theorem areHomotopic_largePrRKappaDuality_comp_largePrLKappaDuality (κ : Cardinal.{u}) :
    AreHomotopic (largePrRKappaDuality.{u} κ ≫ largePrLKappaDuality.{u} κ)
      (𝟙 (largePrRKappa.{u} κ : SSet.{u + 2}).op) := by
  let S_RK := (largePrRKappa.{u} κ : SSet.{u + 2})
  let : S_RK.Quasicategory := quasicategory_largePrRKappa.{u} κ
  let : S_RK.op.Quasicategory := quasicategory_op
  let : (largeCatInfinity.{u}).op.Quasicategory := quasicategory_op
  let jR := Subcomplex.homOfLE (largePrRKappa_le_prR.{u} κ)
  have h1 : AreHomotopic
      ((largePrRKappaDuality.{u} κ ≫ largePrLKappaDuality.{u} κ) ≫
        opFunctor.map (largePrRKappa.{u} κ).ι)
      (𝟙 S_RK.op ≫ opFunctor.map (largePrRKappa.{u} κ).ι) := by
    have hLhs : (largePrRKappaDuality.{u} κ ≫ largePrLKappaDuality.{u} κ) ≫
        opFunctor.map (largePrRKappa.{u} κ).ι =
        (opFunctor.map jR ≫ (prROpToPrL.{u} ≫ prLToPrROp.{u})) ≫
          opFunctor.map prR.{u}.ι := by
      have hSub : opFunctor.map (largePrRKappa.{u} κ).ι =
          opFunctor.map jR ≫ opFunctor.map prR.{u}.ι := by
        rw [← Functor.map_comp, Subcomplex.homOfLE_ι]
      rw [hSub, ← Category.assoc (largePrRKappaDuality.{u} κ ≫ largePrLKappaDuality.{u} κ),
        Category.assoc (largePrRKappaDuality.{u} κ), largePrLKappaDuality_comp_inclusion,
        ← Category.assoc (largePrRKappaDuality.{u} κ), largePrRKappaDuality_comp_inclusion,
        Category.assoc (opFunctor.map jR)]
    have hRhs : 𝟙 S_RK.op ≫ opFunctor.map (largePrRKappa.{u} κ).ι =
        (opFunctor.map jR ≫ 𝟙 _) ≫ opFunctor.map prR.{u}.ι := by
      rw [Category.id_comp, Category.comp_id, ← Functor.map_comp, Subcomplex.homOfLE_ι]
    rw [hLhs, hRhs]
    exact (prROpToPrL_comp_prLToPrROp.{u}.comp_left (opFunctor.map jR)).comp_right _
  let f := largePrRKappaDuality.{u} κ ≫ largePrLKappaDuality.{u} κ
  let g := 𝟙 S_RK.op
  let f' : S_RK.op.op ⟶ S_RK := opFunctor.map f ≫ (opFunctorCompOpFunctorIso.app S_RK).hom
  let g' : S_RK.op.op ⟶ S_RK := opFunctor.map g ≫ (opFunctorCompOpFunctorIso.app S_RK).hom
  have hNat (k : S_RK.op ⟶ S_RK.op) :
      (opFunctor.map k ≫ (opFunctorCompOpFunctorIso.app S_RK).hom) ≫ (largePrRKappa.{u} κ).ι =
        opFunctor.map (k ≫ opFunctor.map (largePrRKappa.{u} κ).ι) ≫
          (opFunctorCompOpFunctorIso.app largeCatInfinity.{u}).hom := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  have h2 : AreHomotopic (f' ≫ (largePrRKappa.{u} κ).ι) (g' ≫ (largePrRKappa.{u} κ).ι) := by
    rw [hNat f, hNat g]
    exact h1.op.comp_right _
  have h3 : AreHomotopic f' g' := areHomotopic_of_comp_prRKappa_ι.{u, u + 1} κ h2
  have hBack (k : S_RK.op ⟶ S_RK.op) :
      (opFunctorCompOpFunctorIso.app S_RK.op).inv ≫
        opFunctor.map (opFunctor.map k ≫ (opFunctorCompOpFunctorIso.app S_RK).hom) = k := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  have h4 := h3.op.comp_left (opFunctorCompOpFunctorIso.app S_RK.op).inv
  rwa [hBack f, hBack g] at h4

/-- **HTT Notation 5.5.7.7 (main duality theorem `Pr^L_κ ≃ (Pr^R_κ)^op`).** -/
theorem categoricalEquivalences_largePrLKappaDuality (κ : Cardinal.{u}) :
    SSet.categoricalEquivalences (largePrLKappaDuality.{u} κ) := by
  let : (largePrLKappa.{u} κ : SSet.{u + 2}).Quasicategory := quasicategory_largePrLKappa.{u} κ
  let : (largePrRKappa.{u} κ : SSet.{u + 2}).Quasicategory := quasicategory_largePrRKappa.{u} κ
  let : (largePrRKappa.{u} κ : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  exact (SSet.categoricalEquivalences_iff_exists_inverse (largePrLKappaDuality.{u} κ)).2
    ⟨largePrRKappaDuality.{u} κ,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        (areHomotopic_largePrLKappaDuality_comp_largePrRKappaDuality.{u} κ),
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        (areHomotopic_largePrRKappaDuality_comp_largePrLKappaDuality.{u} κ)⟩

/-- Inverse direction `(Pr^R_κ)^op ≃ Pr^L_κ` of HTT Notation 5.5.7.7. -/
theorem categoricalEquivalences_largePrRKappaDuality (κ : Cardinal.{u}) :
    SSet.categoricalEquivalences (largePrRKappaDuality.{u} κ) := by
  let : (largePrLKappa.{u} κ : SSet.{u + 2}).Quasicategory := quasicategory_largePrLKappa.{u} κ
  let : (largePrRKappa.{u} κ : SSet.{u + 2}).Quasicategory := quasicategory_largePrRKappa.{u} κ
  let : (largePrRKappa.{u} κ : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  exact (SSet.categoricalEquivalences_iff_exists_inverse (largePrRKappaDuality.{u} κ)).2
    ⟨largePrLKappaDuality.{u} κ,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        (areHomotopic_largePrRKappaDuality_comp_largePrLKappaDuality.{u} κ),
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
        (areHomotopic_largePrLKappaDuality_comp_largePrRKappaDuality.{u} κ)⟩

end

end HigherToposTheory



