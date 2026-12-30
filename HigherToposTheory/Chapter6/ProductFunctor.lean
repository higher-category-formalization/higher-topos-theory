module

public import HigherToposTheory.Chapter5.ProductColimits
public import HigherToposTheory.Chapter6.AdjunctionCounits

import HigherToposTheory.Chapter6.ProductConnectivity
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Transformations into a product functor

Let `Y` be an ∞-category and `ι` a set. If the diagonal functor `Y ⟶ ∏_ι Y` has a right adjoint `m`,
then `m(v)` is a product of the objects `v i`. This file states this in a form which can be used for
functors with values in `Y`.

- `pi_homotopyCategory_bijective`: a morphism of the homotopy category of a product `∏ X i` is a
  family of morphisms of the homotopy categories of the `X i`.
- `exists_productTransformations`: there are transformations `ε i : m ⟶ pr i` which exhibit `m(v)`
  as a product of the `v i` in the homotopy category. A family of transformations `a ⟶ pr i ∘ b`
  gives a transformation `a ⟶ m ∘ b`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

open SliceClassification

noncomputable section

/-! ### Morphisms in the homotopy category of a product -/

private theorem homMk_congr_edge {C : SSet.{u}} {x y : C _⦋0⦌} {e e' : Edge x y}
    (h : e.edge = e'.edge) : homMk e = homMk e' := by
  rw [Edge.ext h]

/-- **The homotopy category of a product.** A morphism of the homotopy category of a product of
∞-categories is the same as a family of morphisms of the homotopy categories of the factors. -/
theorem pi_homotopyCategory_bijective {ι : Type u} {X : ι → SSet.{u}}
    (hX : ∀ i, (X i).Quasicategory) (a b : (∏ᶜ X) _⦋0⦌) : Function.Bijective
      fun (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) (i : ι) ↦
        ((mapHomotopyCategory (Pi.π X i)).map φ :
          HomotopyCategory.mk ((Pi.π X i).app (op ⦋0⦌) a) ⟶
            HomotopyCategory.mk ((Pi.π X i).app (op ⦋0⦌) b)) := by
  have := quasicategory_pi_of_factors hX
  constructor
  · intro φ ψ h
    obtain ⟨e, rfl⟩ := exists_homMk_eq φ
    obtain ⟨f, rfl⟩ := exists_homMk_eq ψ
    have t (i : ι) := compStruct_of_homMk_comp_eq
      (show homMk (e.map (Pi.π X i)) ≫ homMk (Edge.id _) = homMk (f.map (Pi.π X i)) by
        rw [HomotopyCategory.homMk_id, Category.comp_id]
        exact congrFun h i)
    obtain ⟨σ, hσ⟩ := exists_pi_simplex fun i ↦ (t i).some.simplex
    have hδ (k : Fin 3) (i : ι) : (Pi.π X i).app (op ⦋1⦌) ((∏ᶜ X).δ k σ) =
        (X i).δ k (t i).some.simplex := by
      rw [← hσ i]
      exact ConcreteCategory.congr_hom ((Pi.π X i).naturality (SimplexCategory.δ k).op) σ
    have hc : Edge.CompStruct e (Edge.id b) f :=
      { simplex := σ
        d₂ := pi_simplex_ext fun i ↦ (hδ 2 i).trans (t i).some.d₂
        d₀ := pi_simplex_ext fun i ↦ (hδ 0 i).trans ((t i).some.d₀.trans
          (ConcreteCategory.congr_hom ((Pi.π X i).naturality (SimplexCategory.σ (0 : Fin 1)).op)
            b).symm)
        d₁ := pi_simplex_ext fun i ↦ (hδ 1 i).trans (t i).some.d₁ }
    have h' := HomotopyCategory.homMk_comp_homMk hc
    rwa [HomotopyCategory.homMk_id, Category.comp_id] at h'
  · intro φ
    choose e he using fun i ↦ exists_homMk_eq (φ i)
    obtain ⟨f, hf⟩ := exists_pi_edge e
    exact ⟨homMk f, funext fun i ↦ (homMk_congr_edge (hf i)).trans (he i)⟩

/-! ### Transformations with replaced endpoints -/

/-- A transformation, with functors replaced by equal ones. -/
@[expose] def homotopyOfEq {K Y : SSet.{u}} {f g f' g' : K ⟶ Y} (H : SSet.Homotopy f g)
    (hf : f = f') (hg : g = g') : SSet.Homotopy f' g' := by
  subst hf hg
  exact H

theorem homotopyOfEq_homEdge {K Y : SSet.{u}} {f g f' g' : K ⟶ Y} (H : SSet.Homotopy f g)
    (hf : f = f') (hg : g = g') (x : K _⦋0⦌) :
    (homEdge (homotopyOfEq H hf hg) x).edge = (homEdge H x).edge := by
  subst hf hg
  rfl

private theorem eqToHom_comp_homMk {C : SSet.{u}} {x x' y : C _⦋0⦌} (h : x = x') (e : Edge x' y)
    (e' : Edge x y) (he : e.edge = e'.edge) :
    eqToHom (congrArg HomotopyCategory.mk h) ≫ homMk e = homMk e' := by
  subst h
  rw [eqToHom_refl, Category.id_comp, Edge.ext he]

private theorem eqToHom_comp_homMk_comm {C : SSet.{u}} {x x' y y' : C _⦋0⦌} (hx : x = x')
    (hy : y = y') (e : Edge x y) (e' : Edge x' y') (he : e.edge = e'.edge) :
    eqToHom (congrArg HomotopyCategory.mk hx) ≫ homMk e' =
      homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hy) := by
  subst hx hy
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]

/-- If the composite of two edges is an identity, then so is, up to equalities of objects, the
composite of two edges with the same underlying simplices. -/
private theorem homMk_comp_eq_eqToHom {C : SSet.{u}} {x y z x' y' : C _⦋0⦌} {e : Edge x y}
    {f : Edge y z} {e' : Edge x' y'} {f' : Edge y' x'} (he : e.edge = e'.edge)
    (hf : f.edge = f'.edge) (h : homMk e' ≫ homMk f' = 𝟙 _) (hxz : x = z) :
    homMk e ≫ homMk f = eqToHom (congrArg HomotopyCategory.mk hxz) := by
  subst hxz
  obtain rfl : x = x' := e.src_eq.symm.trans ((congrArg (C.δ 1) he).trans e'.src_eq)
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg (C.δ 0) he).trans e'.tgt_eq)
  rw [Edge.ext he, Edge.ext hf, h, eqToHom_refl]

/-! ### Transformations into the right adjoint of the diagonal -/

/-- **Transformations into a product functor.** Let `m : ∏_ι Y ⟶ Y` be right adjoint to the
diagonal. There are transformations `ε i` from `m` to the projections with two properties. A
morphism `y ⟶ m(v)` in the homotopy category is the same as a family of morphisms `y ⟶ v i`. A
family
of transformations `β i : a ⟶ b ≫ pr i` is given by a transformation `a ⟶ b ≫ m`. -/
theorem exists_productTransformations {ι : Type u} {Y : SSet.{u}} [Y.Quasicategory]
    {m : (∏ᶜ fun _ : ι ↦ Y) ⟶ Y} (hm : IsQuasicategoryLeftAdjoint (Pi.lift fun _ : ι ↦ 𝟙 Y) m) :
    ∃ ε : ∀ i, SSet.Homotopy m (Pi.π (fun _ : ι ↦ Y) i),
      (∀ (y : Y _⦋0⦌) (v : (∏ᶜ fun _ : ι ↦ Y) _⦋0⦌), Function.Bijective
        fun (g : HomotopyCategory.mk y ⟶ HomotopyCategory.mk (m.app (op ⦋0⦌) v)) (i : ι) ↦
          g ≫ homMk (homEdge (ε i) v)) ∧
      ∀ {Z : SSet.{u}} (a : Z ⟶ Y) (b : Z ⟶ ∏ᶜ fun _ : ι ↦ Y)
        (β : ∀ i, SSet.Homotopy a (b ≫ Pi.π (fun _ : ι ↦ Y) i)),
          ∃ γ : SSet.Homotopy a (b ≫ m), ∀ (z : Z _⦋0⦌) (i : ι),
            (homMk (homEdge γ z) ≫ homMk (homEdge (ε i) (b.app (op ⦋0⦌) z)) :
              HomotopyCategory.mk (a.app (op ⦋0⦌) z) ⟶ HomotopyCategory.mk
                ((Pi.π (fun _ : ι ↦ Y) i).app (op ⦋0⦌) (b.app (op ⦋0⦌) z))) =
              homMk (homEdge (β i) z) := by
  let W := ∏ᶜ fun _ : ι ↦ Y
  let p (i : ι) : W ⟶ Y := Pi.π (fun _ : ι ↦ Y) i
  let d : Y ⟶ W := Pi.lift fun _ : ι ↦ 𝟙 Y
  have : W.Quasicategory := quasicategory_pi_of_factors fun _ ↦ inferInstance
  have hd (i : ι) : d ≫ p i = 𝟙 Y := Pi.lift_comp_π _ _
  have hdx {n : SimplexCategoryᵒᵖ} (i : ι) (y : Y.obj n) : (p i).app n (d.app n y) = y :=
    ConcreteCategory.congr_hom (congr_app (hd i) n) y
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hm
  obtain ⟨ε₀, htri, hbij⟩ := exists_counit η hη
  let ε (i : ι) : SSet.Homotopy m (p i) := homotopyOfEq (homotopyPostcomp (p i) ε₀)
    (by rw [Category.assoc, hd, Category.comp_id]) (Category.id_comp _)
  have hε (i : ι) (v : W _⦋0⦌) : (homEdge (ε i) v).edge = ((homEdge ε₀ v).map (p i)).edge :=
    (homotopyOfEq_homEdge _ _ _ v).trans (congrArg Edge.edge (homEdge_homotopyPostcomp (p i) ε₀ v))
  have hη' (i : ι) (y : Y _⦋0⦌) : homMk (homEdge η y) ≫ homMk (homEdge (ε i) (d.app (op ⦋0⦌) y)) =
      eqToHom (congrArg HomotopyCategory.mk (hdx i y).symm) := by
    refine homMk_comp_eq_eqToHom (e' := ((homEdge η y).map d).map (p i))
      (f' := (homEdge ε₀ (d.app (op ⦋0⦌) y)).map (p i)) (hdx i _).symm (hε i _) ?_ (hdx i y).symm
    exact ((mapHomotopyCategory (p i)).map_comp _ _).symm.trans
      ((congrArg (mapHomotopyCategory (p i)).map (htri y)).trans
        ((mapHomotopyCategory (p i)).map_id _))
  refine ⟨ε, fun y v ↦ ?_, fun {Z} a b β ↦ ?_⟩
  · have h := (pi_homotopyCategory_bijective (X := fun _ : ι ↦ Y) (fun _ ↦ inferInstance)
      (d.app (op ⦋0⦌) y) v).comp (hbij y v)
    have hc (i : ι) : Function.Bijective
        fun φ : HomotopyCategory.mk ((p i).app (op ⦋0⦌) (d.app (op ⦋0⦌) y)) ⟶
          HomotopyCategory.mk ((p i).app (op ⦋0⦌) v) ↦
            eqToHom (congrArg HomotopyCategory.mk (hdx i y).symm) ≫ φ :=
      ⟨fun φ ψ h ↦ (cancel_epi _).1 h, fun φ ↦ ⟨eqToHom
        (congrArg HomotopyCategory.mk (hdx i y)) ≫ φ,
        by simp⟩⟩
    refine Eq.mpr (congrArg Function.Bijective (funext fun g ↦ funext fun i ↦ ?_))
      ((Function.Bijective.piMap hc).comp h)
    obtain ⟨g, rfl⟩ := exists_homMk_eq g
    refine Eq.trans ?_ (congrArg (eqToHom (congrArg HomotopyCategory.mk (hdx i y).symm) ≫ ·)
      ((mapHomotopyCategory (p i)).map_comp (homMk (g.map d)) (homMk (homEdge ε₀ v))).symm)
    refine Eq.symm ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (mapHomotopyCategory (p i)).map (homMk (homEdge ε₀ v)))
        (eqToHom_comp_homMk_comm
      (hdx i y).symm (hdx i _).symm g ((g.map d).map (p i)) (hdx i _).symm)).trans ?_))
    refine (Category.assoc _ _ _).trans (congrArg (homMk g ≫ ·) ?_)
    exact eqToHom_comp_homMk (hdx i _).symm ((homEdge ε₀ v).map (p i)) _ (hε i v).symm
  · let M : Z ⊗ (Δ[1] : SSet.{u}) ⟶ W := Pi.lift fun i ↦ (β i).h
    have hM (i : ι) : M ≫ p i = (β i).h := Pi.lift_comp_π _ _
    let B : SSet.Homotopy (a ≫ d) b :=
      { h := M
        h₀ := by
          change SSet.ι₀ ≫ M = a ≫ d
          refine Pi.hom_ext _ _ fun i ↦ ?_
          refine (Category.assoc _ _ _).trans ((congrArg (SSet.ι₀ ≫ ·) (hM i)).trans ?_)
          refine (β i).h₀.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
          exact (Category.comp_id a).symm.trans (congrArg (a ≫ ·) (hd i).symm)
        h₁ := by
          change SSet.ι₁ ≫ M = b
          refine Pi.hom_ext _ _ fun i ↦ ?_
          exact (Category.assoc _ _ _).trans ((congrArg (SSet.ι₁ ≫ ·) (hM i)).trans (β i).h₁)
        rel := ((SSet.Subcomplex.isInitialBot (X := Z)).isInitialObj
          (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
    have hB (i : ι) (z : Z _⦋0⦌) : ((homEdge B z).map (p i)).edge = (homEdge (β i) z).edge := by
      apply SSet.yonedaEquiv.symm.injective
      refine (SSet.yonedaEquiv_symm_comp _ _).symm.trans ?_
      refine (congrArg (· ≫ p i) (homEdge_yoneda B z)).trans ((Category.assoc _ _ _).trans ?_)
      refine Eq.trans ?_ (homEdge_yoneda (β i) z).symm
      exact congrArg (_ ≫ ·) (hM i)
    let K₁ : SSet.Homotopy a ((a ≫ d) ≫ m) := homotopyPrecomp a η
    obtain ⟨γ, hγ⟩ := exists_homotopy_comp K₁ (homotopyPostcomp m B)
    refine ⟨γ, fun z i ↦ ?_⟩
    have h₁ : homMk (homEdge γ z) = homMk (homEdge η (a.app (op ⦋0⦌) z)) ≫
        homMk ((homEdge B z).map m) := by
      rw [← hγ]
      exact congrArg₂ (· ≫ ·) (congrArg homMk (homEdge_homotopyPrecomp a η z))
        (congrArg homMk (homEdge_homotopyPostcomp m B z))
    refine (congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (homMk (homEdge η (a.app (op ⦋0⦌) z)) ≫ ·)
      (homEdge_naturality (ε i) (homEdge B z))).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ _) (hη' i (a.app (op ⦋0⦌) z))).trans ?_
    exact eqToHom_comp_homMk (hdx i _).symm ((homEdge B z).map (p i)) _ (hB i z)

end

end HigherToposTheory
