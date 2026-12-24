module

public import HigherToposTheory.Chapter6.StrictKanHomotopyPullbacks
public import HigherToposTheory.Chapter6.CatInfinityStrictLimits
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.AdjointColimitPreservation

/-!
# Strict pushout squares in coherent nerves

Let `B` be a simplicial category whose Hom complexes are Kan complexes. A commutative square of
arrows of `B` gives a square in the coherent nerve of `B`. The main theorem
`isPushoutSquare_of_homotopyPullback` says that it is a pushout square if for every object `z` the
square of the Kan complexes `Hom(-, z)` is a homotopy pullback square. The form
`isPushoutSquare_commSquareDiagram` starts from the four arrows.

This is one direction of
[HTT Theorem 4.2.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=275), for colimits over
the span. The proof passes to the opposite simplicial category and detects the pullback square by
the corepresentable functors.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory.RelativeNerve
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

private theorem nerve_hom_ext_thin {X : SSet.{u}} {J : Type u} [SmallCategory J] [Quiver.IsThin J]
    {f g : X ⟶ nerve J}
    (h : ∀ x : X _⦋0⦌, (f.app (op ⦋0⦌) x).obj 0 = (g.app (op ⦋0⦌) x).obj 0) : f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  let ι : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop k
  have hf := congrArg (fun F : (nerve J).obj (op ⦋0⦌) ↦ F.obj 0)
    (ConcreteCategory.congr_hom (f.naturality ι.op) x)
  have hg := congrArg (fun F : (nerve J).obj (op ⦋0⦌) ↦ F.obj 0)
    (ConcreteCategory.congr_hom (g.naturality ι.op) x)
  exact hf.symm.trans ((h (X.map ι.op x)).trans hg)

private def squareDoubleOp : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] :=
  squareOpIso.inv ≫ opFunctor.map squareOpIso.inv ≫ (opFunctorCompOpFunctorIso.app _).hom

private theorem squareDoubleOp_eq : squareDoubleOp.{u} = 𝟙 _ := by
  rw [← cancel_mono squareIsoNerve.hom]
  apply nerve_hom_ext_thin
  rintro ⟨x, y⟩
  refine ULift.ext (Prod.ext ?_ ?_)
  · exact Fin.rev_rev (stdSimplex.asOrderHom x 0)
  · exact Fin.rev_rev (stdSimplex.asOrderHom y 0)

/-- A square is a pushout square if and only if the opposite square is a pullback square. -/
private theorem isPushoutSquare_iff_isPullbackSquare_opposite {C : SSet.{u}} [C.Quasicategory]
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    IsPushoutSquare σ ↔ IsPullbackSquare (squareOpIso.inv ≫ opFunctor.map σ) := by
  rw [isPullbackSquare_iff_isPushoutSquare_op]
  have : C.op.Quasicategory := quasicategory_op
  have : C.op.op.Quasicategory := quasicategory_op
  let e : C.op.op ≅ C := opFunctorCompOpFunctorIso.app C
  have he : SimplicialMap.IsCategoricalEquivalence e.hom :=
    .of_categoricalEquivalences _ (MorphismProperty.of_isIso _ _)
  have h : σ = (squareOpIso.inv ≫ opFunctor.map (squareOpIso.inv ≫ opFunctor.map σ)) ≫ e.hom := by
    have h₁ := opFunctorCompOpFunctorIso.hom.naturality σ
    have h₂ := congrArg (· ≫ σ) squareDoubleOp_eq
    refine (Category.id_comp σ).symm.trans (h₂.symm.trans ?_)
    simp only [squareDoubleOp, Functor.map_comp, Category.assoc]
    exact congrArg (squareOpIso.inv ≫ opFunctor.map squareOpIso.inv ≫ ·) h₁.symm
  refine Iff.trans (iff_of_eq (congrArg IsPushoutSquare h)) ?_
  refine Iff.trans (iff_of_eq (congrArg IsColimitDiagram (Category.assoc _ _ _).symm)) ?_
  exact isColimitDiagram_comp_iff_of_isCategoricalEquivalence he _

section SquareDiagram

variable {C : Type*} [Category* C] {P A B S : C} (fst : P ⟶ A) (snd : P ⟶ B) (f : A ⟶ S) (g : B ⟶ S)
  (w : fst ≫ f = snd ≫ g)

/-- A commutative square in a category as a diagram on the square poset. The arrow `fst` lies over
`(0, 0) ⟶ (1, 0)` and `snd` lies over `(0, 0) ⟶ (0, 1)`. -/
@[expose] def commSquareDiagram : SquarePoset.{u} ⥤ C :=
  squarePosetDiagram (ComposableArrows.mk₁ (ComposableArrows.homMk₁ fst g w.symm :
    ComposableArrows.mk₁ snd ⟶ ComposableArrows.mk₁ f))

theorem commSquareDiagram_map₁ (h : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩) :
    (commSquareDiagram fst snd f g w).map h = fst := by
  simp [commSquareDiagram, squarePosetDiagram]

theorem commSquareDiagram_map₂ (h : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩) :
    (commSquareDiagram fst snd f g w).map h = snd := by
  simp [commSquareDiagram, squarePosetDiagram]

theorem commSquareDiagram_map₃ (h : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) :
    (commSquareDiagram fst snd f g w).map h = f := by
  simp [commSquareDiagram, squarePosetDiagram]

theorem commSquareDiagram_map₄ (h : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) :
    (commSquareDiagram fst snd f g w).map h = g := by
  simp [commSquareDiagram, squarePosetDiagram]

end SquareDiagram

/-- The order-reversing symmetry of the square poset. -/
def squarePosetRev : SquarePoset.{u} ⥤ SquarePoset.{u}ᵒᵖ where
  obj p := op ⟨(p.down.1.rev, p.down.2.rev)⟩
  map h := (homOfLE (show (⟨_⟩ : SquarePoset.{u}) ≤ ⟨_⟩ from
    ⟨Fin.rev_le_rev.2 (leOfHom h).1, Fin.rev_le_rev.2 (leOfHom h).2⟩)).op

private theorem squareIsoNerve_rev :
    squareIsoNerve.{u}.hom ≫ nerveMap squarePosetRev.{u} =
      (squareOpIso.{u}.inv ≫ opFunctor.map squareIsoNerve.{u}.hom) ≫
        (nerveOpIso SquarePoset.{u}).inv := by
  have : Quiver.IsThin SquarePoset.{u}ᵒᵖ := fun x y ↦ ⟨fun f g ↦
    Quiver.Hom.unop_inj (Subsingleton.elim f.unop g.unop)⟩
  apply nerve_hom_ext_thin
  intro x
  let y := squareOpIso.{u}.inv.app (op ⦋0⦌) x
  refine Eq.trans ?_ (congrArg (fun F : ComposableArrows SquarePoset.{u}ᵒᵖ 0 ↦ F.obj 0)
    (nerveOpIso_inv_app SquarePoset.{u} (squareIsoNerve.hom.app (op ⦋0⦌) (opObjEquiv y)))).symm
  obtain ⟨x₁, x₂⟩ := x
  rfl

section Opposite

variable {B : SmallSimplicialCategory.{u}}

/-- The ordinary functor to the simplicial opposite which corresponds to a functor `G`. -/
private def oppositeDiagram {D : Type u} [SmallCategory D] (G : D ⥤ ForgetEnrichment SSet.{u} B) :
    Dᵒᵖ ⥤ ForgetEnrichment SSet.{u} (NativeCoherentOpposite.O B) :=
  G.op ⋙ forgetEnrichmentOppositeEquivalence.inverse SSet.{u} B

private theorem ordinaryToSimplicialNerve_opposite {D : Type u} [SmallCategory D]
    (G : D ⥤ ForgetEnrichment SSet.{u} B) :
    (nerveOpIso D).inv ≫ nerveMap (oppositeDiagram G) ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u} (NativeCoherentOpposite.O B)) =
      opFunctor.map (nerveMap G ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} B)) ≫
          (simplicialNerveOppositeIso (ForgetEnrichment SSet.{u} B)).hom := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro c'
  obtain ⟨c, rfl⟩ := opObjEquiv.symm.surjective c'
  refine (congrArg (fun z ↦ (nerveMap (oppositeDiagram G) ≫ ordinaryToSimplicialNerve
    (ForgetEnrichment SSet.{u} (NativeCoherentOpposite.O B))).app (op ⦋n⦌) z)
      (nerveOpIso_inv_app D c)).trans ?_
  refine EnrichedFunctor.ext SSet.{u} (fun i ↦ rfl) fun i j ↦ ?_
  by_cases h : i.as.down ≤ j.as.down
  · let a := (NativeCoherentOpposite.revForward ⦋n⦌).obj i
    let b := (NativeCoherentOpposite.revForward ⦋n⦌).obj j
    have hr : b.unop.as.down ≤ a.unop.as.down := Fin.rev_le_rev.mpr h
    let x : ComposableArrows (ForgetEnrichment SSet.{u} B) n := c ⋙ G
    change ((ordinaryChainSimplex (reverseNerveChain D c ⋙ oppositeDiagram G)).map i j) ≫ 𝟙 _ =
      (NativeCoherentOpposite.revForward ⦋n⦌).map i j ≫
        (ordinaryChainSimplex x).map b.unop a.unop
    rw [ordinaryChainSimplex_map x _ _ hr, ordinaryChainSimplex_map _ _ _ h]
    refine (Category.comp_id _).trans ?_
    exact (congrArg (· ≫ eHomEquiv SSet.{u} (x.map (homOfLE hr)))
      (CartesianMonoidalCategory.toUnit_unique _ _)).trans (Category.assoc _ _ _)
  · exact (simplicialThickening_isInitial_of_lt i j (lt_of_not_ge h)).hom_ext _ _

private theorem unit_whisker_braiding {A E C : SSet.{u}} (g : 𝟙_ SSet.{u} ⟶ E) (c : E ⊗ A ⟶ C) :
    (ρ_ A).inv ≫ A ◁ g ≫ (β_ A E).hom ≫ c = (λ_ A).inv ≫ g ▷ A ≫ c := by
  have h : (ρ_ A).inv ≫ (β_ A (𝟙_ SSet.{u})).hom = (λ_ A).inv := by
    rw [Iso.inv_comp_eq, Iso.eq_comp_inv, braiding_leftUnitor]
  rw [BraidedCategory.braiding_naturality_right_assoc, reassoc_of% h]

private theorem eHomWhiskerLeft_opposite {x y : ForgetEnrichment SSet.{u} B} (f : x ⟶ y)
    (z : ForgetEnrichment SSet.{u} B) :
    eHomWhiskerLeft SSet.{u} (show ForgetEnrichment SSet.{u} (NativeCoherentOpposite.O B) from op z)
        ((forgetEnrichmentOppositeEquivalence.inverse SSet.{u} B).map f.op) =
      eHomWhiskerRight SSet.{u} f z := by
  exact unit_whisker_braiding (eHomEquiv SSet.{u} f) (eComp SSet.{u} x y z)

private theorem isLimitDiagram_square_of_eq (H : SquarePoset.{u} ⥤ SSet.{u})
    (hH : ∀ a, (H.obj a).KanComplex)
    {f₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩} {f₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩}
    {g₁ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩} {g₂ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩}
    {p : H.obj ⟨(1, 0)⟩ ⟶ H.obj ⟨(1, 1)⟩} {q : H.obj ⟨(0, 1)⟩ ⟶ H.obj ⟨(1, 1)⟩}
    (hp : H.map g₁ = p) (hq : H.map g₂ = q) (hg : Fibration p) (c : H.obj ⟨(0, 0)⟩ ⟶ pullback p q)
    (hc : HasSimplicialHomotopyInverse c) (h₁ : c ≫ pullback.fst _ _ = H.map f₁)
    (h₂ : c ≫ pullback.snd _ _ = H.map f₂) :
    IsLimitDiagram (strictKanCone squareConeChart.{u} H hH) := by
  subst hp hq
  exact isLimitDiagram_strictKanCone_square_of_homotopyPullback H hH f₁ f₂ g₁ g₂ hg c hc h₁ h₂

/-- **Strict pushout squares.** Let `B` be a simplicial category whose Homs are Kan complexes. A
strictly commutative square in `B` gives a pushout square in the coherent nerve of `B` if for every
`z` the square of the Kan complexes `Hom(-, z)` is a homotopy pullback: one of the two maps to the
lower right corner is a Kan fibration, and the map from the upper left corner to the strict pullback
is a homotopy equivalence. -/
theorem isPushoutSquare_of_homotopyPullback (hKan : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (G : SquarePoset.{u} ⥤ ForgetEnrichment SSet.{u} B)
    (a₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩) (a₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩)
    (b₁ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩) (b₂ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩)
    (hfib : ∀ z, Fibration (eHomWhiskerRight SSet.{u} (G.map a₁) z))
    (hpb : ∀ z, ∃ c : (G.obj ⟨(1, 1)⟩ ⟶[SSet.{u}] z) ⟶
      pullback (eHomWhiskerRight SSet.{u} (G.map a₁) z) (eHomWhiskerRight SSet.{u} (G.map a₂) z),
      HasSimplicialHomotopyInverse c ∧
      c ≫ pullback.fst _ _ = eHomWhiskerRight SSet.{u} (G.map b₁) z ∧
      c ≫ pullback.snd _ _ = eHomWhiskerRight SSet.{u} (G.map b₂) z) :
    IsPushoutSquare (squareIsoNerve.hom ≫ nerveMap G ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} B)) := by
  let N := simplicialNerveFunctor.obj B
  have : N.Quasicategory := @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} B) _ _ hKan
  have hKan' (x y : NativeCoherentOpposite.O B) : (x ⟶[SSet.{u}] y).KanComplex :=
    hKan y.unop x.unop
  let N' := simplicialNerveFunctor.obj (NativeCoherentOpposite.O B)
  have : N'.Quasicategory := @SimplicialNerve.quasicategory
    (ForgetEnrichment SSet.{u} (NativeCoherentOpposite.O B)) _ _ hKan'
  have : N.op.Quasicategory := quasicategory_op
  let e : N.op ≅ N' := simplicialNerveOppositeIso (ForgetEnrichment SSet.{u} B)
  have he : SimplicialMap.IsCategoricalEquivalence e.hom :=
    .of_categoricalEquivalences _ (MorphismProperty.of_isIso _ _)
  let τ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ N := squareIsoNerve.hom ≫ nerveMap G ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} B)
  change IsPushoutSquare τ
  rw [isPushoutSquare_iff_isPullbackSquare_opposite, IsPullbackSquare]
  refine (isLimitDiagram_comp_iff_of_isCategoricalEquivalence he _).1 ?_
  let F := squarePosetRev.{u} ⋙ oppositeDiagram G
  have h : (horn22LeftConeIsoSquare.hom ≫ squareOpIso.inv ≫ opFunctor.map τ) ≫ e.hom =
      squareConeChart ≫ nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u} (NativeCoherentOpposite.O B)) := by
    have h₁ := ordinaryToSimplicialNerve_opposite G
    have h₂ := squareIsoNerve_rev.{u}
    refine Eq.trans (b := horn22LeftConeIsoSquare.hom ≫ (squareOpIso.inv ≫
      opFunctor.map squareIsoNerve.hom) ≫ opFunctor.map (nerveMap G ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} B)) ≫ e.hom) ?_ ?_
    · dsimp only [τ]
      rw [Functor.map_comp]
      simp only [Category.assoc]
      rfl
    · refine (congrArg (horn22LeftConeIsoSquare.hom ≫ ·) (congrArg (_ ≫ ·) h₁.symm)).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg (horn22LeftConeIsoSquare.hom ≫ ·) ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂.symm).trans ?_)
      rfl
  rw [h]
  refine isLimitDiagram_strictCoherentCone_of_strictKanCone hKan' F _ fun z ↦ ?_
  obtain ⟨c, hc, h₁, h₂⟩ := hpb z.unop
  let f₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let f₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let g₁ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let g₂ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let H := enrichedDiagramHomFunctor (NativeCoherentOpposite.O B) F z
  have e₁ : H.map g₁ = eHomWhiskerRight SSet.{u} (G.map a₁) z.unop :=
    eHomWhiskerLeft_opposite (G.map a₁) z.unop
  have e₂ : H.map g₂ = eHomWhiskerRight SSet.{u} (G.map a₂) z.unop :=
    eHomWhiskerLeft_opposite (G.map a₂) z.unop
  have e₃ : H.map f₁ = eHomWhiskerRight SSet.{u} (G.map b₁) z.unop :=
    eHomWhiskerLeft_opposite (G.map b₁) z.unop
  have e₄ : H.map f₂ = eHomWhiskerRight SSet.{u} (G.map b₂) z.unop :=
    eHomWhiskerLeft_opposite (G.map b₂) z.unop
  exact isLimitDiagram_square_of_eq H _ e₁ e₂ (hfib z.unop) c hc (h₁.trans e₃.symm)
    (h₂.trans e₄.symm)

private theorem exists_map_pullback {H K L M Q : SSet.{u}} {p : K ⟶ M} {q : L ⟶ M} {q₁ : Q ⟶ K}
    {q₂ : Q ⟶ L} (hQ : IsPullback q₁ q₂ p q) {c : H ⟶ Q} (hc : HasSimplicialHomotopyInverse c)
    {h : H ⟶ K} {k : H ⟶ L} (h₁ : c ≫ q₁ = h) (h₂ : c ≫ q₂ = k) :
    ∃ c : H ⟶ pullback p q, HasSimplicialHomotopyInverse c ∧ c ≫ pullback.fst p q = h ∧
      c ≫ pullback.snd p q = k := by
  refine ⟨c ≫ hQ.isoPullback.hom, ?_, by rw [Category.assoc, hQ.isoPullback_hom_fst, h₁],
    by rw [Category.assoc, hQ.isoPullback_hom_snd, h₂]⟩
  obtain ⟨t, ⟨H₁⟩, ⟨H₂⟩⟩ := hc
  refine ⟨hQ.isoPullback.inv ≫ t, ?_, ?_⟩
  · rw [Category.assoc, Iso.hom_inv_id_assoc]
    exact ⟨H₁⟩
  · obtain ⟨K⟩ := KanHomotopyCategory.homotopy_postcomp H₂ hQ.isoPullback.hom
    obtain ⟨L⟩ := KanHomotopyCategory.homotopy_precomp hQ.isoPullback.inv K
    have e₁ : (hQ.isoPullback.inv ≫ t) ≫ c ≫ hQ.isoPullback.hom =
        hQ.isoPullback.inv ≫ (t ≫ c) ≫ hQ.isoPullback.hom := by simp only [Category.assoc]
    have e₂ : 𝟙 (pullback p q) = hQ.isoPullback.inv ≫ 𝟙 Q ≫ hQ.isoPullback.hom := by simp
    rw [e₁, e₂]
    exact ⟨L⟩

/-- The strict pushout criterion for a commutative square of arrows, with an arbitrary model `Q` of
the strict pullback of Hom complexes. -/
theorem isPushoutSquare_commSquareDiagram (hKan : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    {p a b s : ForgetEnrichment SSet.{u} B} {fst : p ⟶ a} {snd : p ⟶ b} {f : a ⟶ s} {g : b ⟶ s}
    (w : fst ≫ f = snd ≫ g) (hfib : ∀ z, Fibration (eHomWhiskerRight SSet.{u} snd z))
    (hpb : ∀ z, ∃ (Q : SSet.{u}) (q₁ : Q ⟶ (b ⟶[SSet.{u}] z)) (q₂ : Q ⟶ (a ⟶[SSet.{u}] z))
      (c : (s ⟶[SSet.{u}] z) ⟶ Q),
      IsPullback q₁ q₂ (eHomWhiskerRight SSet.{u} snd z) (eHomWhiskerRight SSet.{u} fst z) ∧
      HasSimplicialHomotopyInverse c ∧
      c ≫ q₁ = eHomWhiskerRight SSet.{u} g z ∧ c ≫ q₂ = eHomWhiskerRight SSet.{u} f z) :
    IsPushoutSquare (squareIsoNerve.hom ≫ nerveMap (commSquareDiagram fst snd f g w) ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} B)) := by
  let a₁ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(0, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let a₂ : (⟨(0, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 0)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let b₁ : (⟨(0, 1)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  let b₂ : (⟨(1, 0)⟩ : SquarePoset.{u}) ⟶ ⟨(1, 1)⟩ := homOfLE (ULift.up_le.2 (by decide))
  refine isPushoutSquare_of_homotopyPullback hKan _ a₁ a₂ b₁ b₂ ?_ ?_
  · intro z
    rw [commSquareDiagram_map₂]
    exact hfib z
  · intro z
    rw [commSquareDiagram_map₁, commSquareDiagram_map₂, commSquareDiagram_map₃,
      commSquareDiagram_map₄]
    obtain ⟨Q, q₁, q₂, c, hQ, hc, h₁, h₂⟩ := hpb z
    exact exists_map_pullback hQ hc h₁ h₂

end Opposite

end

end HigherToposTheory
