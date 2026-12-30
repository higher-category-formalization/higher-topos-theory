module

public import HigherToposTheory.Chapter7.RelativeNerveMappingSections
public import HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
public import HigherToposTheory.Chapter7.RelativeSingularSheafification
public import HigherToposTheory.Chapter7.SpacesOverBaseModel

import HigherToposTheory.Chapter1.KanModelStructure
import HigherToposTheory.Chapter1.SimplicialModelCriterion
import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter1.SingularWeakEquivalences
import HigherToposTheory.Chapter7.ConstantSimplicialPresheaves
import all HigherToposTheory.Chapter7.CoveringNerveSheafCriterion
import all HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf
import all HigherToposTheory.Chapter7.SpacesOverBaseModel
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-!
# Relative sheafification on mapping spaces (HTT Theorem 7.1.4.3, mapping-space form)

[HTT Theorem 7.1.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=720) (April 9, 2017,
printed p. 702) asserts that for a projectively cofibrant simplicial presheaf `F` on a basis `B`
of paracompact opens of a paracompact Hausdorff space `X`, the unit `F ⟶ Sing_X(|F|_X)` exhibits
`Sing_X(|F|_X)` as a sheafification of `F`.

`HigherToposTheory.RelativeSingularSheafification.relativeRealization_unit_sheafification` states
this as a bijection on Hom-sets in the projective homotopy category. This file derives the
stronger *mapping-space* form from that file's HTT Lemma 7.1.4.2 and derived-counit theorem: for a
cofibrant replacement `q : Q ⟶ Sing_X(|F|_X)` with lift `u : F ⟶ Q` of the unit and any objectwise
Kan sheaf `H`, precomposition `Map(Q, H) ⟶ Map(F, H)` is a weak homotopy equivalence of Kan
complexes. Taking `π₀` recovers the Hom-set bijection.

The file also records the simplicial mapping-space toolkit used downstream: the tensor–mapping
adjunction `simplicialPresheafMappingEquiv`, invariance of mapping spaces under weak equivalences
of objectwise Kan targets, and the Kan property of mapping spaces out of cofibrant presheaves.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet TopologicalSpace Topology
open CartesianMonoidalCategory
open HigherToposTheory.SpacesOverBaseModel
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Simplicial mapping spaces of presheaves -/

section SimplicialMappingInvariance

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

local instance : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

private theorem simplicialPresheafMappingPostcomp_id {C : Type u} [Category.{u} C]
    (P F : C ⥤ SSet.{u}) :
    simplicialPresheafMappingPostcomp P (𝟙 F) = 𝟙 _ := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro α
  exact Category.comp_id α

private theorem simplicialPresheafMappingPostcomp_comp {C : Type u} [Category.{u} C]
    (P : C ⥤ SSet.{u}) {F G H : C ⥤ SSet.{u}} (f : F ⟶ G) (g : G ⟶ H) :
    simplicialPresheafMappingPostcomp P (f ≫ g) =
      simplicialPresheafMappingPostcomp P f ≫ simplicialPresheafMappingPostcomp P g := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro α
  exact (Category.assoc α f g).symm

theorem simplicialPresheafMapping_precomp_postcomp {C : Type u} [Category.{u} C]
    {P Q F G : C ⥤ SSet.{u}} (u : P ⟶ Q) (f : F ⟶ G) :
    simplicialPresheafMappingPostcomp Q f ≫ simplicialPresheafMappingPrecomp G u =
      simplicialPresheafMappingPrecomp F u ≫ simplicialPresheafMappingPostcomp P f := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro α
  exact Category.assoc (presheafTensorMapLeft u (stdSimplex.obj n.unop)) α f

private abbrev mapSimplexId (n : SimplexCategoryᵒᵖ) :
    (stdSimplex.{u}.obj n.unop).obj n :=
  SSet.yonedaEquiv (𝟙 (stdSimplex.{u}.obj n.unop))

private theorem mapSimplexId_map {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    (stdSimplex.{u}.map f.unop).app n (mapSimplexId n) =
      (stdSimplex.{u}.obj m.unop).map f (mapSimplexId m) := by
  rw [mapSimplexId, ← SSet.yonedaEquiv_comp, Category.id_comp]
  have hf := (SSet.yonedaEquiv_naturality f.unop (𝟙 (stdSimplex.{u}.obj m.unop))).symm
  simpa only [Category.comp_id, Quiver.Hom.op_unop] using hf

/-- Adjunction equivalence `(K ⟶ Map(P, F)) ≃ (presheafTensor P K ⟶ F)`. -/
def simplicialPresheafMappingEquiv {C : Type u} [Category.{u} C]
    (P F : C ⥤ SSet.{u}) (K : SSet.{u}) :
    (K ⟶ simplicialPresheafMappingSpace P F) ≃ (presheafTensor P K ⟶ F) where
  toFun a :=
    { app := fun V ↦
        { app := fun n ↦ TypeCat.ofHom fun x ↦ ((a.app n x.2).app V).app n (x.1, mapSimplexId n)
          naturality := fun {m n} f ↦ by
            apply ConcreteCategory.hom_ext; intro x
            have ha := a.naturality_apply f x.2
            let z : ((presheafTensor P (stdSimplex.obj m.unop)).obj V).obj m := (x.1, mapSimplexId m)
            have hn := ConcreteCategory.congr_hom (((a.app m x.2).app V).naturality f) z
            change ((a.app n (K.map f x.2)).app V).app n ((P.obj V).map f x.1, mapSimplexId n) = _
            rw [ha]
            change ((a.app m x.2).app V).app n
              ((P.obj V).map f x.1, (stdSimplex.map f.unop).app n (mapSimplexId n)) = _
            rw [mapSimplexId_map]
            exact hn }
      naturality := fun {V W} f ↦ by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
        let z : ((presheafTensor P (stdSimplex.obj n.unop)).obj V).obj n := (x.1, mapSimplexId n)
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app ((a.app n x.2).naturality f) n) z }
  invFun a :=
    { app := fun n ↦ TypeCat.ofHom fun x ↦
        presheafTensorMapRight P (SSet.yonedaEquiv.symm x) ≫ a
      naturality := fun {m n} f ↦ by
        apply ConcreteCategory.hom_ext; intro x; apply NatTrans.ext; funext V
        change P.obj V ◁ SSet.yonedaEquiv.symm (K.map f x) ≫ _ =
          P.obj V ◁ stdSimplex.map f.unop ≫ P.obj V ◁ SSet.yonedaEquiv.symm x ≫ _
        have hy : stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm x =
            SSet.yonedaEquiv.symm (K.map f x) := by
          simpa only [Quiver.Hom.op_unop] using SSet.yonedaEquiv_symm_naturality_left f.unop x
        rw [← hy, whiskerLeft_comp, Category.assoc] }
  left_inv a := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
    apply NatTrans.ext; funext V; apply NatTrans.ext; funext m
    apply ConcreteCategory.hom_ext; intro z
    let f : m.unop ⟶ n.unop := stdSimplex.objEquiv z.2
    have hId : (stdSimplex.map f).app m (mapSimplexId m) = z.2 := by
      rw [mapSimplexId, ← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_map]
      exact Equiv.symm_apply_apply _ _
    have hx : (SSet.yonedaEquiv.symm x).app m z.2 = K.map f.op x :=
      SSet.yonedaEquiv_symm_app x z.2
    change ((a.app m ((SSet.yonedaEquiv.symm x).app m z.2)).app V).app m (z.1, mapSimplexId m) = _
    rw [hx, a.naturality_apply f.op x]
    change ((a.app n x).app V).app m (z.1, (stdSimplex.map f).app m (mapSimplexId m)) = _
    rw [hId]
    rfl
  right_inv a := by
    apply NatTrans.ext; funext V; apply NatTrans.ext; funext n
    apply ConcreteCategory.hom_ext; intro z
    change (a.app V).app n (z.1, (SSet.yonedaEquiv.symm z.2).app n (mapSimplexId n)) = _
    rw [SSet.yonedaEquiv_symm_app_id]
    rfl

private theorem simplicialPresheafMappingEquiv_comp_left {C : Type u} [Category.{u} C]
    (P F : C ⥤ SSet.{u}) {K L : SSet.{u}} (f : K ⟶ L)
    (a : L ⟶ simplicialPresheafMappingSpace P F) :
    simplicialPresheafMappingEquiv P F K (f ≫ a) =
      presheafTensorMapRight P f ≫ simplicialPresheafMappingEquiv P F L a := by
  apply NatTrans.ext; funext V; apply NatTrans.ext; funext n
  apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
  rfl

private theorem simplicialPresheafMappingEquiv_comp_postcomp {C : Type u} [Category.{u} C]
    (P : C ⥤ SSet.{u}) {F G : C ⥤ SSet.{u}} (K : SSet.{u})
    (a : K ⟶ simplicialPresheafMappingSpace P F) (η : F ⟶ G) :
    simplicialPresheafMappingEquiv P G K (a ≫ simplicialPresheafMappingPostcomp P η) =
      simplicialPresheafMappingEquiv P F K a ≫ η := by
  apply NatTrans.ext; funext V; apply NatTrans.ext; funext n
  apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
  rfl

variable {B : Type u} [Preorder B]

private theorem isProjectivelyFibrant_iff_kanValues_preorder (F : Bᵒᵖ ⥤ SSet.{u}) :
    IsFibrant F ↔ ∀ V, (F.obj V).KanComplex := by
  rw [isFibrant_iff, fibration_iff, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
  refine forall_congr' fun V ↦ ?_
  have hT : IsTerminal ((⊤_ (Bᵒᵖ ⥤ SSet.{u})).obj V) :=
    terminalIsTerminal.isTerminalObj ((evaluation Bᵒᵖ SSet.{u}).obj V)
  exact ((SSet.modelCategoryQuillen.fibration_iff ((terminal.from F).app V)).symm).trans
    (isFibrant_iff_of_isTerminal _ hT).symm

private theorem eHomWhiskerLeft_eq_simplicialPresheafMappingPostcomp
    {P F G : Bᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G) :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    ((eHomFunctor SSet.{u} (Bᵒᵖ ⥤ SSet.{u})).obj (op P)).map f =
      simplicialPresheafMappingPostcomp P f := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro α
  apply NatTrans.ext; funext V; apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
  rfl

/-- For a projectively cofibrant `P : Bᵒᵖ ⥤ SSet.{u}`, postcomposition by a projective trivial
fibration is a trivial Kan fibration on `simplicialPresheafMappingSpace P -`. -/
private theorem rlp_monomorphisms_mappingPostcomp {P F G : Bᵒᵖ ⥤ SSet.{u}}
    [IsCofibrant P] (f : F ⟶ G) (hf : trivialFibrations (Bᵒᵖ ⥤ SSet.{u}) f) :
    (monomorphisms SSet.{u}).rlp (simplicialPresheafMappingPostcomp P f) := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  obtain ⟨T, hT⟩ := projectiveKanQuillen_isSimplicialModelCategory B
  intro K L i hi
  let : Mono i := hi
  have hcof : Cofibration ((T.tensor.obj P).map i) :=
    T.cofibration_tensorParameter hT.1 P i
  have hllp : HasLiftingProperty ((T.tensor.obj P).map i) f :=
    ((trivialFibrations_llp (Bᵒᵖ ⥤ SSet.{u})).symm ▸ (cofibration_iff _).1 hcof) f hf
  rw [← eHomWhiskerLeft_eq_simplicialPresheafMappingPostcomp (P := P) f]
  exact ((T.tensorHom.adj P).hasLiftingProperty_iff i f).1 hllp

/-- For a projectively cofibrant `P : Bᵒᵖ ⥤ SSet.{u}`, postcomposition by a projective weak
equivalence between objectwise Kan presheaves is a weak homotopy equivalence of mapping complexes. -/
theorem weakEquivalence_mappingPostcomp {P F G : Bᵒᵖ ⥤ SSet.{u}}
    [IsCofibrant P] (hF : ∀ V, (F.obj V).KanComplex) (hG : ∀ V, (G.obj V).KanComplex)
    (f : F ⟶ G) (hf : ∀ V, simplicialGeometricWeakEquivalences (f.app V)) :
    simplicialGeometricWeakEquivalences (simplicialPresheafMappingPostcomp P f) := by
  have : IsFibrant F := (isProjectivelyFibrant_iff_kanValues_preorder F).2 hF
  have : IsFibrant G := (isProjectivelyFibrant_iff_kanValues_preorder G).2 hG
  have : WeakEquivalence f := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    exact hf
  obtain ⟨h⟩ := (inferInstance : Nonempty (FibrantBrownFactorization f))
  have htriv : ∀ {A D : Bᵒᵖ ⥤ SSet.{u}} (q : A ⟶ D) [Fibration q] [WeakEquivalence q],
      simplicialGeometricWeakEquivalences (simplicialPresheafMappingPostcomp P q) := by
    intro A D q _ _
    have hrlp := rlp_monomorphisms_mappingPostcomp (P := P) q (mem_trivialFibrations q)
    rw [← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp] at hrlp
    exact hrlp.2
  have hp := htriv h.p
  have hr := htriv h.r
  have hi : simplicialGeometricWeakEquivalences (simplicialPresheafMappingPostcomp P h.i) :=
    simplicialGeometricWeakEquivalences.of_postcomp _ _ hr (by
      rw [← simplicialPresheafMappingPostcomp_comp, h.i_r, simplicialPresheafMappingPostcomp_id]
      exact simplicialGeometricWeakEquivalences.id_mem _)
  rw [← h.fac, simplicialPresheafMappingPostcomp_comp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hi hp

/-- For a projectively cofibrant `P : Bᵒᵖ ⥤ SSet.{u}` and objectwise Kan `F`,
`simplicialPresheafMappingSpace P F` is a Kan complex. -/
theorem kanComplex_simplicialPresheafMappingSpace (P F : Bᵒᵖ ⥤ SSet.{u})
    [IsCofibrant P] (hF : ∀ V, (F.obj V).KanComplex) :
    (simplicialPresheafMappingSpace P F).KanComplex := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  obtain ⟨T, hT⟩ := projectiveKanQuillen_isSimplicialModelCategory B
  have : IsFibrant F := (isProjectivelyFibrant_iff_kanValues_preorder F).2 hF
  have : ((eHomFunctor SSet.{u} (Bᵒᵖ ⥤ SSet.{u})).obj (op P)).IsRightAdjoint :=
    (T.tensorHom.adj P).isRightAdjoint
  have hTerm : IsTerminal (simplicialPresheafMappingSpace P (⊤_ (Bᵒᵖ ⥤ SSet.{u}))) :=
    terminalIsTerminal.isTerminalObj ((eHomFunctor SSet.{u} (Bᵒᵖ ⥤ SSet.{u})).obj (op P))
  have hfib_post : Fibration (simplicialPresheafMappingPostcomp P (terminal.from F)) := by
    rw [SSet.modelCategoryQuillen.fibration_iff]
    intro _ _ _ hj
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
    obtain ⟨n, ⟨i⟩⟩ := hj
    let j := (SSet.horn (n + 1) i).ι
    have hj_anod : anodyneExtensions j := SSet.anodyneExtensions.horn_ι i
    let Q := Functor.PushoutObjObj.ofHasPushout T.tensor (initial.to P) j
    let R := Functor.PushoutObjObj.ofIsInitialLeft T.tensor (initial.to P) j
      initialIsInitial
    have hQ := hT.2 (initial.to P) j inferInstance inferInstance (Or.inr hj_anod)
    let e := Q.isPushout.isoIsPushout _ _ R.isPushout
    have w : e.hom ≫ R.ι = Q.ι := by apply Q.hom_ext <;> simp [e]
    let e' : Arrow.mk Q.ι ≅ Arrow.mk R.ι :=
      Arrow.isoMk e (Iso.refl _) (by simpa only [Arrow.mk_hom, Iso.refl_hom, Category.comp_id] using w)
    have hR : trivialCofibrations (Bᵒᵖ ⥤ SSet.{u}) ((T.tensor.obj P).map j) :=
      ((trivialCofibrations (Bᵒᵖ ⥤ SSet.{u})).arrow_mk_iso_iff e').1 hQ
    have hllp : HasLiftingProperty ((T.tensor.obj P).map j) (terminal.from F) :=
      ((fibrations_llp (Bᵒᵖ ⥤ SSet.{u})).symm ▸ hR) (terminal.from F) (fibration_iff _ |>.1 inferInstance)
    rw [← eHomWhiskerLeft_eq_simplicialPresheafMappingPostcomp (P := P) (terminal.from F)]
    exact ((T.tensorHom.adj P).hasLiftingProperty_iff j (terminal.from F)).1 hllp
  exact (isFibrant_iff_of_isTerminal (simplicialPresheafMappingPostcomp P (terminal.from F))
    hTerm).2 hfib_post

end SimplicialMappingInvariance

/-! ### Section 2: HTT Theorem 7.1.4.3 on mapping spaces -/

section Theorem7143

variable {X : TopCat.{u}}

/-- Precomposition on `sliceMappingSpace - Y` sends weak equivalences between cofibrant objects
in `spacesOverBaseModelCategory X B` to weak equivalences of Kan complexes. -/
theorem sliceMappingPrecomp_weakEquivalence_of_cofibrant {B : Set (Opens X)}
    {A D : Over X}
    (hA : letI := spacesOverBaseModelCategory X B; IsCofibrant A)
    (hD : letI := spacesOverBaseModelCategory X B; IsCofibrant D)
    (f : A ⟶ D) (hf : letI := spacesOverBaseModelCategory X B; WeakEquivalence f)
    (Y : Over X) :
    simplicialGeometricWeakEquivalences (sliceMappingPrecomp Y f) := by
  let _ := kanQuillenModelCategory.{u}
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := spacesOverBaseModelCategory X B
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have : IsCofibrant A := hA
  have : IsCofibrant D := hD
  have : WeakEquivalence f := hf
  obtain ⟨T, hT⟩ := spacesOverBase_isSimplicialModelCategory X B
  obtain ⟨h⟩ := (inferInstance : Nonempty (CofibrantBrownFactorization f))
  have htriv : ∀ {P Q : Over X} (j : P ⟶ Q) [Cofibration j] [WeakEquivalence j],
      simplicialGeometricWeakEquivalences (sliceMappingPrecomp Y j) := by
    intro P Q j _ _
    have hY_fib : Fibration (terminal.from Y) := by
      rw [fibration_iff, spacesOverBaseModelCategory_fibrations]
      intro V
      have hterm : IsTerminal ((relativeSingularBasisPresheaf B (⊤_ (Over X))).obj (op V)) := by
        refine IsTerminal.ofUniqueHom (fun K ↦
          { app := fun n ↦ TypeCat.ofHom fun _ ↦
              ⟨⟨fun p ↦ (terminal.from (Over.mk (Opens.inclusion' V.1))).left p.1,
                (terminal.from (Over.mk (Opens.inclusion' V.1))).left.hom.continuous.comp
                  continuous_fst⟩, fun p ↦
                ConcreteCategory.congr_hom (Over.w (terminal.from (Over.mk (Opens.inclusion' V.1)))) p.1⟩
            naturality := fun _ _ _ ↦ by
              apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; ext p; rfl }) ?_
        intro K g
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
        apply Subtype.ext; ext ⟨u, t⟩
        let f1 : Over.mk (Opens.inclusion' V.1) ⟶ ⊤_ (Over X) :=
          Over.homMk (TopCat.ofHom ⟨fun u' ↦ (g.app n x).val (u', t),
            (g.app n x).val.continuous.comp (continuous_id.prodMk continuous_const)⟩)
            (by ext u'; exact (g.app n x).property (u', t))
        have h1 : f1 = terminal.from _ := terminal.hom_ext _ _
        exact ConcreteCategory.congr_hom (congrArg CommaMorphism.left h1) u
      let : (relativeSingularSet Y V.1).KanComplex := relativeSingularSet_kanComplex Y V.1
      have hfibV : Fibration (relativeSingularPostcomp (terminal.from Y) V.1) :=
        (isFibrant_iff_of_isTerminal (relativeSingularPostcomp (terminal.from Y) V.1) hterm).1
          inferInstance
      exact (SSet.modelCategoryQuillen.fibration_iff _).1 hfibV
    have : ((eHomFunctor SSet.{u} (Over X)).obj (op P)).IsRightAdjoint :=
      (T.tensorHom.adj P).isRightAdjoint
    have : ((eHomFunctor SSet.{u} (Over X)).obj (op Q)).IsRightAdjoint :=
      (T.tensorHom.adj Q).isRightAdjoint
    have hTermP : IsTerminal (P ⟶[SSet.{u}] ⊤_ (Over X)) :=
      terminalIsTerminal.isTerminalObj ((eHomFunctor SSet.{u} (Over X)).obj (op P))
    have hTermQ : IsTerminal (Q ⟶[SSet.{u}] ⊤_ (Over X)) :=
      terminalIsTerminal.isTerminalObj ((eHomFunctor SSet.{u} (Over X)).obj (op Q))
    let PB := Functor.PullbackObjObj.ofHasPullback (eHomFunctor SSet.{u} (Over X)) j (terminal.from Y)
    let hIsoPB : PB.pt ≅ (P ⟶[SSet.{u}] Y) :=
      { hom := PB.fst
        inv := PB.isPullback.lift (𝟙 _) (hTermQ.from _) (hTermP.hom_ext _ _)
        hom_inv_id := by
          apply PB.isPullback.hom_ext
          · simp
          · exact hTermQ.hom_ext _ _
        inv_hom_id := by simp }
    have hPB_eq : PB.π ≫ hIsoPB.hom = sliceMappingPrecomp Y j := by
      change PB.π ≫ PB.fst = sliceMappingPrecomp Y j
      refine PB.π_fst.trans ?_
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro s
      apply Subtype.ext; ext z; rfl
    have hrlp : (monomorphisms SSet.{u}).rlp (sliceMappingPrecomp Y j) := by
      intro K L i hi
      let : Mono i := hi
      have hpp := hT.2 j i inferInstance inferInstance (Or.inl inferInstance)
      have hllp : HasLiftingProperty (T.pushoutProduct j i) (terminal.from Y) :=
        ((fibrations_llp (Over X)).symm ▸ hpp) (terminal.from Y) ((fibration_iff _).1 hY_fib)
      have hPB_lift : HasLiftingProperty i PB.π :=
        (T.hasLiftingProperty_mappingComparison j i (terminal.from Y)).1 hllp
      rw [← hPB_eq]
      have : IsIso hIsoPB.hom := Iso.isIso_hom hIsoPB
      have : HasLiftingProperty i hIsoPB.hom := inferInstance
      infer_instance
    rw [← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp] at hrlp
    exact hrlp.2
  have hs := htriv h.s
  have hi := htriv h.i
  have hp : simplicialGeometricWeakEquivalences (sliceMappingPrecomp Y h.p) :=
    simplicialGeometricWeakEquivalences.of_postcomp _ _ hs (by
      rw [← sliceMappingPrecomp_comp, h.s_p, sliceMappingPrecomp_id]
      exact simplicialGeometricWeakEquivalences.id_mem _)
  rw [← h.fac, sliceMappingPrecomp_comp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hp hi

/-- **HTT Theorem 7.1.4.3, mapping-space form.** Let `X` be a Hausdorff space and `B` a
finite-intersection basis of paracompact opens of `X` containing `⊥`. For a projectively cofibrant
`F : Bᵒᵖ ⥤ SSet.{u}`, a projectively cofibrant replacement `q : Q ⟶ Sing_X(|F|_X)|_B` with a lift
`u : F ⟶ Q` of the unit (`u ≫ q = η_F`), and any objectwise Kan sheaf `H` on `B`, precomposition
`simplicialPresheafMappingPrecomp H u : Map(Q, H) ⟶ Map(F, H)` is a weak homotopy equivalence.

This strengthens the Hom-set bijection
`RelativeSingularSheafification.relativeRealization_unit_sheafification` (its `π₀`); the proof uses
that file's HTT Lemma 7.1.4.2 and derived-counit theorem. -/
theorem relativeSheafification_mappingPrecomp_weakEquivalence_of_basis
    [T2Space X] {B : Set (Opens X)}
    (hBasis : IsTopologicalBasis (Set.range fun W : B ↦ (W.1 : Set X)))
    (hInter : ∀ S : Finset B, RealizedCoveringNerve.intersection (id : B → B) S ∈ B)
    (hBot : (⊥ : Opens X) ∈ B)
    (hParacompact : ∀ W : B, ParacompactSpace W.1)
    (F : Bᵒᵖ ⥤ SSet.{u})
    (hF_cof : letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsCofibrant F)
    {Q : Bᵒᵖ ⥤ SSet.{u}}
    (hQ_cof : letI := projectiveKanQuillenModelCategory Bᵒᵖ; IsCofibrant Q)
    (q : Q ⟶ relativeSingularBasisPresheaf B (RelativeRealization.obj F))
    (hq : ∀ U, simplicialGeometricWeakEquivalences (q.app U))
    (u : F ⟶ Q)
    (hu : u ≫ q = RelativeRealization.homEquiv F (RelativeRealization.obj F) (𝟙 _))
    (H : Bᵒᵖ ⥤ SSet.{u})
    (hH_kan : ∀ U, (H.obj U).KanComplex)
    (hH_sh : letI := basisOpensSemilatticeInf hInter
      IsSimplicialPresheafSheaf (basisOpensCover (B := B)) H) :
    simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp H u) := by
  let : SemilatticeInf B := basisOpensSemilatticeInf hInter
  let _ := kanQuillenModelCategory.{u}
  let _ := projectiveKanQuillenModelCategory Bᵒᵖ
  let _ := spacesOverBaseModelCategory X B
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hKanSing : ∀ (G : Bᵒᵖ ⥤ SSet.{u}) (V : Bᵒᵖ),
      ((G ⋙ toTop ⋙ TopCat.toSSet).obj V).KanComplex :=
    fun G V ↦ singularSet_kanComplex (toTop.obj (G.obj V))
  let facR := factorizationData (cofibrations (Bᵒᵖ ⥤ SSet.{u}))
    (trivialFibrations (Bᵒᵖ ⥤ SSet.{u})) (initial.to H)
  have hR_cof : IsCofibrant facR.Z :=
    (isCofibrant_iff_of_isInitial facR.i initialIsInitial).2 ((cofibration_iff _).2 facR.hi)
  have hr_weq : ∀ U : Bᵒᵖ, simplicialGeometricWeakEquivalences (facR.p.app U) := by
    have h := facR.hp.2
    rwa [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
  have hR_sh : IsSimplicialPresheafSheaf (basisOpensCover (B := B))
      (facR.Z ⋙ toTop ⋙ TopCat.toSSet) := by
    have h1 : ∀ U : Bᵒᵖ, simplicialGeometricWeakEquivalences
        ((Functor.whiskerRight facR.p (toTop ⋙ TopCat.toSSet)).app U) := fun U ↦
      simplicialGeometricWeakEquivalences.of_precomp _ _
        (simplicialGeometricWeakEquivalences_unit _)
        ((sSetTopAdj.unit.naturality (facR.p.app U)).symm ▸
          simplicialGeometricWeakEquivalences.comp_mem _ _ (hr_weq U)
            (simplicialGeometricWeakEquivalences_unit _))
    have h2 : ∀ U : Bᵒᵖ, simplicialGeometricWeakEquivalences
        ((Functor.whiskerLeft H sSetTopAdj.unit).app U) :=
      fun U ↦ simplicialGeometricWeakEquivalences_unit _
    have hSingH : IsSimplicialPresheafSheaf (basisOpensCover (B := B))
        (H ⋙ toTop ⋙ TopCat.toSSet) :=
      (isSimplicialPresheafSheaf_iff_of_weakEquivalence _ hH_kan (hKanSing H) _ h2).1 hH_sh
    exact (isSimplicialPresheafSheaf_iff_of_weakEquivalence _
      (hKanSing facR.Z) (hKanSing H) _ h1).2 hSingH
  -- HTT Lemma 7.1.4.2 (`RelativeSingularSheafification`) for the cofibrant sheaf `facR.Z`.
  have hηR : ∀ U : Bᵒᵖ, simplicialGeometricWeakEquivalences
      ((RelativeRealization.homEquiv facR.Z (RelativeRealization.obj facR.Z) (𝟙 _)).app U) := by
    have : IsCofibrant facR.Z := hR_cof
    have hSheafR : RelativeSingularSheafification.IsHomotopySheaf
        (basisOpensCover (B := B)) facR.Z :=
      (RelativeSingularSheafification.isHomotopySheaf_iff_singReal _ _).2 hR_sh
    have h := RelativeSingularSheafification.isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf
      hBasis hInter hBot hParacompact facR.Z hSheafR
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
    exact h
  let SingH := H ⋙ toTop ⋙ TopCat.toSSet
  let SingR := facR.Z ⋙ toTop ⋙ TopCat.toSSet
  let SingRelR := relativeSingularBasisPresheaf B (RelativeRealization.obj facR.Z)
  let SingSingRelR := SingRelR ⋙ toTop ⋙ TopCat.toSSet
  let w1 : H ⟶ SingH := Functor.whiskerLeft H sSetTopAdj.unit
  let w2 : SingR ⟶ SingH := Functor.whiskerRight facR.p (toTop ⋙ TopCat.toSSet)
  let w3' : SingR ⟶ SingSingRelR :=
    Functor.whiskerRight (RelativeRealization.homEquiv facR.Z (RelativeRealization.obj facR.Z) (𝟙 _))
      (toTop ⋙ TopCat.toSSet)
  let w4' : SingRelR ⟶ SingSingRelR := Functor.whiskerLeft SingRelR sSetTopAdj.unit
  have hw1 : ∀ U, simplicialGeometricWeakEquivalences (w1.app U) :=
    fun U ↦ simplicialGeometricWeakEquivalences_unit _
  have hw2 : ∀ U, simplicialGeometricWeakEquivalences (w2.app U) := fun U ↦
    simplicialGeometricWeakEquivalences.of_precomp _ _
      (simplicialGeometricWeakEquivalences_unit _)
      ((sSetTopAdj.unit.naturality (facR.p.app U)).symm ▸
        simplicialGeometricWeakEquivalences.comp_mem _ _ (hr_weq U)
          (simplicialGeometricWeakEquivalences_unit _))
  have hw3' : ∀ U, simplicialGeometricWeakEquivalences (w3'.app U) := fun U ↦
    simplicialGeometricWeakEquivalences.of_precomp _ _
      (simplicialGeometricWeakEquivalences_unit _)
      ((sSetTopAdj.unit.naturality _).symm ▸
        simplicialGeometricWeakEquivalences.comp_mem _ _ (hηR U)
          (simplicialGeometricWeakEquivalences_unit _))
  have hw4' : ∀ U, simplicialGeometricWeakEquivalences (w4'.app U) :=
    fun U ↦ simplicialGeometricWeakEquivalences_unit _
  have hReal_u : WeakEquivalence ((relativeRealizationFunctor X B).map u) := by
    let eps : RelativeRealization.obj Q ⟶ RelativeRealization.obj F :=
      (RelativeRealization.homEquiv Q (RelativeRealization.obj F)).symm q
    have heps : WeakEquivalence eps :=
      have : IsCofibrant Q := hQ_cof
      have : WeakEquivalence q := by
        rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
        exact hq
      have h := RelativeSingularSheafification.isWeakEquivalence_relativeRealization_derivedCounit
        hBasis hInter hBot hParacompact (RelativeRealization.obj F) Q q
      have he : ((relativeRealizationAdjunction X B).homEquiv Q
          (RelativeRealization.obj F)).symm q = eps := by
        dsimp only [relativeRealizationAdjunction, eps]
        rw [Adjunction.mkOfHomEquiv_homEquiv]
        rfl
      he ▸ h
    have hcomp : (relativeRealizationFunctor X B).map u ≫ eps = 𝟙 (RelativeRealization.obj F) := by
      apply (RelativeRealization.homEquiv F (RelativeRealization.obj F)).injective
      have hnat := (relativeRealizationAdjunction X B).homEquiv_naturality_left u eps
      change u ≫ RelativeRealization.homEquiv Q (RelativeRealization.obj F) eps = _
      rw [Equiv.apply_symm_apply]
      exact hu
    have : WeakEquivalence (𝟙 (RelativeRealization.obj F)) :=
      (weakEquivalence_iff _).2 ((weakEquivalences (Over X)).id_mem _)
    exact weakEquivalence_of_postcomp_of_fac hcomp
  have hQ_adj := relativeRealization_isQuillenAdjunction X B
  have : PreservesColimits (relativeRealizationFunctor X B) :=
    relativeRealization_preservesColimits X B
  have hF_over_cof : IsCofibrant (RelativeRealization.obj F) := by
    have h1 := hQ_adj.map_cofibration (initial.to F) ((cofibration_iff _).1 ((isCofibrant_iff F).1 hF_cof))
    have hInit : IsInitial ((relativeRealizationFunctor X B).obj (⊥_ (Bᵒᵖ ⥤ SSet.{u}))) :=
      initialIsInitial.isInitialObj (relativeRealizationFunctor X B)
    exact (isCofibrant_iff_of_isInitial _ hInit).2 ((cofibration_iff _).2 h1)
  have hQ_over_cof : IsCofibrant (RelativeRealization.obj Q) := by
    have h1 := hQ_adj.map_cofibration (initial.to Q) ((cofibration_iff _).1 ((isCofibrant_iff Q).1 hQ_cof))
    have hInit : IsInitial ((relativeRealizationFunctor X B).obj (⊥_ (Bᵒᵖ ⥤ SSet.{u}))) :=
      initialIsInitial.isInitialObj (relativeRealizationFunctor X B)
    exact (isCofibrant_iff_of_isInitial _ hInit).2 ((cofibration_iff _).2 h1)
  have hSlice_weq : simplicialGeometricWeakEquivalences
      (sliceMappingPrecomp (RelativeRealization.obj facR.Z)
        ((relativeRealizationFunctor X B).map u)) :=
    sliceMappingPrecomp_weakEquivalence_of_cofibrant (B := B) hF_over_cof hQ_over_cof
      ((relativeRealizationFunctor X B).map u) hReal_u (RelativeRealization.obj facR.Z)
  have hRel_weq : simplicialGeometricWeakEquivalences
      (simplicialPresheafMappingPrecomp SingRelR u) := by
    let eQ := RelativeRealization.mappingSpaceIso (RelativeRealization.obj facR.Z) Q
    let eF := RelativeRealization.mappingSpaceIso (RelativeRealization.obj facR.Z) F
    have hnat : sliceMappingPrecomp (RelativeRealization.obj facR.Z)
        ((relativeRealizationFunctor X B).map u) ≫ eF.hom =
        eQ.hom ≫ simplicialPresheafMappingPrecomp SingRelR u := by
      apply NatTrans.ext; funext n; rcases n with ⟨n⟩
      apply ConcreteCategory.hom_ext; intro a
      apply NatTrans.ext; funext V; rcases V with ⟨V⟩
      apply NatTrans.ext; funext m; rcases m with ⟨m⟩
      apply ConcreteCategory.hom_ext; rintro ⟨b, c⟩
      apply Subtype.ext; ext z
      have h1 := RelativeRealization.mappingEquiv_apply (RelativeRealization.obj facR.Z) n
        ((sliceMappingPrecomp (RelativeRealization.obj facR.Z)
          ((relativeRealizationFunctor X B).map u)).app (op n) a) V m b c z
      have h2 := RelativeRealization.mappingEquiv_apply (RelativeRealization.obj facR.Z) n a V m
        ((u.app (op V)).app (op m) b) c z
      have huι : ((relativeRealizationFunctor X B).map u).left (RelativeRealization.ι F V m b z) =
          RelativeRealization.ι Q V m ((u.app (op V)).app (op m) b) z := by
        have h := congrArg (fun τ : F ⟶ relativeSingularBasisPresheaf B (RelativeRealization.obj Q) ↦
            ((τ.app (op V)).app (op m) b).val z)
          ((RelativeRealization.homEquiv F (RelativeRealization.obj Q)).apply_symm_apply
            (u ≫ RelativeRealization.homEquiv Q (RelativeRealization.obj Q) (𝟙 _)))
        exact (RelativeRealization.homEquiv_apply F (RelativeRealization.obj Q)
            ((relativeRealizationFunctor X B).map u) V m b z).symm.trans
          (h.trans (RelativeRealization.homEquiv_apply Q (RelativeRealization.obj Q)
            (𝟙 _) V m ((u.app (op V)).app (op m) b) z))
      exact h1.trans ((congrArg (fun y ↦ a.val (y, z.2.map (stdSimplex.objEquiv c).toOrderHom)) huι).trans h2.symm)
    have hIsoQ : simplicialGeometricWeakEquivalences eQ.hom :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 inferInstance
    have hIsoF : simplicialGeometricWeakEquivalences eF.hom :=
      (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 inferInstance
    have hcomp := simplicialGeometricWeakEquivalences.comp_mem _ _ hSlice_weq hIsoF
    rw [hnat] at hcomp
    exact simplicialGeometricWeakEquivalences.of_precomp _ _ hIsoQ hcomp
  have transfer {G₁ G₂ : Bᵒᵖ ⥤ SSet.{u}}
      (hG₁ : ∀ V, (G₁.obj V).KanComplex) (hG₂ : ∀ V, (G₂.obj V).KanComplex)
      (w : G₁ ⟶ G₂) (hw : ∀ V, simplicialGeometricWeakEquivalences (w.app V)) :
      simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp G₁ u) ↔
        simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp G₂ u) := by
    let : IsCofibrant Q := hQ_cof
    let : IsCofibrant F := hF_cof
    have hpQ := weakEquivalence_mappingPostcomp (P := Q) hG₁ hG₂ w hw
    have hpF := weakEquivalence_mappingPostcomp (P := F) hG₁ hG₂ w hw
    have hcomm := simplicialPresheafMapping_precomp_postcomp u w
    constructor
    · intro h1
      have hcomp := simplicialGeometricWeakEquivalences.comp_mem _ _ h1 hpF
      rw [← hcomm] at hcomp
      exact simplicialGeometricWeakEquivalences.of_precomp _ _ hpQ hcomp
    · intro h2
      have hcomp := simplicialGeometricWeakEquivalences.comp_mem _ _ hpQ h2
      rw [hcomm] at hcomp
      exact simplicialGeometricWeakEquivalences.of_postcomp _ _ hpF hcomp
  have hRel_kan : ∀ V : Bᵒᵖ, (SingRelR.obj V).KanComplex :=
    fun V ↦ relativeSingularSet_kanComplex (RelativeRealization.obj facR.Z) V.unop.1
  have h4 := (transfer hRel_kan (hKanSing _) w4' hw4').1 hRel_weq
  have h3 := (transfer (hKanSing _) (hKanSing _) w3' hw3').2 h4
  have h2 := (transfer (hKanSing _) (hKanSing _) w2 hw2).1 h3
  exact (transfer hH_kan (hKanSing _) w1 hw1).2 h2


/-- **HTT Theorem 7.1.4.3, mapping-space form**, on the basis `paracompactOpens X` of open `F_σ`
subsets of a paracompact Hausdorff space `X`. -/
theorem relativeSheafification_mappingPrecomp_weakEquivalence
    [T2Space X] [ParacompactSpace X]
    (F : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    (hF_cof : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsCofibrant F)
    {Q : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}}
    (hQ_cof : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsCofibrant Q)
    (q : Q ⟶ relativeSingularBasisPresheaf (paracompactOpens X) (RelativeRealization.obj F))
    (hq : ∀ U, simplicialGeometricWeakEquivalences (q.app U))
    (u : F ⟶ Q)
    (hu : u ≫ q = RelativeRealization.homEquiv F (RelativeRealization.obj F) (𝟙 _))
    (H : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    (hH_kan : ∀ U, (H.obj U).KanComplex)
    (hH_sh : IsSimplicialPresheafSheaf (basisOpensCover (B := paracompactOpens X)) H) :
    simplicialGeometricWeakEquivalences (simplicialPresheafMappingPrecomp H u) :=
  relativeSheafification_mappingPrecomp_weakEquivalence_of_basis
    (isTopologicalBasis_paracompactOpens X) (intersection_mem_paracompactOpens X)
    empty_mem_paracompactOpenBasis
    (fun V ↦ paracompactSpace_of_mem_paracompactOpenBasis V.2)
    F hF_cof hQ_cof q hq u hu H hH_kan hH_sh

/-- Existence of a projectively cofibrant replacement `q : Q ⟶ Sing_X(|F|_X)|_B` with lift
`u : F ⟶ Q` (`u ≫ q = η_F`) for any projectively cofibrant `F`. -/
theorem exists_cofibrant_relativeSheafification
    (F : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    (hF_cof : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsCofibrant F) :
    letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    ∃ (Q : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) (_ : IsCofibrant Q)
      (q : Q ⟶ relativeSingularBasisPresheaf (paracompactOpens X) (RelativeRealization.obj F))
      (u : F ⟶ Q),
      (∀ U, simplicialGeometricWeakEquivalences (q.app U)) ∧
      u ≫ q = RelativeRealization.homEquiv F (RelativeRealization.obj F) (𝟙 _) := by
  let B := paracompactOpens X
  let _ := projectiveKanQuillenModelCategory Bᵒᵖ
  let fac := factorizationData (cofibrations (Bᵒᵖ ⥤ SSet.{u}))
    (trivialFibrations (Bᵒᵖ ⥤ SSet.{u}))
    (RelativeRealization.homEquiv F (RelativeRealization.obj F) (𝟙 _))
  have : IsCofibrant F := hF_cof
  have : Cofibration fac.i := (cofibration_iff _).2 fac.hi
  have hQ_cof : IsCofibrant fac.Z := isCofibrant_of_cofibration fac.i
  have hq : ∀ U, simplicialGeometricWeakEquivalences (fac.p.app U) := by
    have h := fac.hp.2
    rwa [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
  exact ⟨fac.Z, hQ_cof, fac.p, fac.i, hq, fac.fac⟩

end Theorem7143

end

end HigherToposTheory
