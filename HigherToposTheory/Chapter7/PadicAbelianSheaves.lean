module

public import HigherToposTheory.Chapter7.PadicCohomologyRefinement
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Discrete integral p-adic representations and abelian sheaves

For the ordinary Wieland site of HTT Warning 7.2.2.31 (April 2017,
printed p.736 / PDF p.754), the kernel-fixed submodules of a discrete
integral representation give an actual abelian sheaf. Its underlying
set-valued sheaf is the existing continuous-action sheaf.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopRep ContRepresentation

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [Fact p.Prime]

local notation "PG" p => Multiplicative ℤ_[p]

/-- The small integral coefficient representations with discrete topology and
continuous orbit maps. -/
def discreteIntegralRepProperty (p : ℕ) [Fact p.Prime] :
    ObjectProperty (TopRep.{0} ℤ (PG p)) :=
  fun A => DiscreteTopology A ∧
    ∀ a : A, Continuous (fun g : ℤ_[p] ↦ A.ρ (Multiplicative.ofAdd g) a)

/-- The actual full subcategory of integral coefficient representations. -/
abbrev DiscreteIntegralRep (p : ℕ) [Fact p.Prime] :=
  (discreteIntegralRepProperty p).FullSubcategory

/-- Forget the integral linear structure, retaining the actual continuous action. -/
def discreteIntegralUnderlyingSet (A : DiscreteIntegralRep p) : ContinuousZpSet.{0} p where
  carrier := A.obj
  action := {
    vadd := fun g x => A.obj.ρ (Multiplicative.ofAdd g) x
    zero_vadd := fun x => by change A.obj.ρ 1 x = x; rw [map_one, one_apply_eq_self]
    add_vadd := fun g h x => by
      change A.obj.ρ (Multiplicative.ofAdd (g + h)) x =
        A.obj.ρ (Multiplicative.ofAdd g) (A.obj.ρ (Multiplicative.ofAdd h) x)
      have hmul := map_mul A.obj.ρ (Multiplicative.ofAdd g) (Multiplicative.ofAdd h)
      exact DFunLike.congr_fun hmul x }
  isOpen_stabilizer := by
    intro x
    let := A.property.1
    change IsOpen ((fun g : ℤ_[p] => A.obj.ρ (Multiplicative.ofAdd g) x) ⁻¹' {x})
    exact (A.property.2 x).isOpen_preimage _ (isOpen_discrete _)

/-- Forget the integral linear structure functorially. -/
def discreteIntegralToContinuousSet (p : ℕ) [Fact p.Prime] :
    DiscreteIntegralRep p ⥤ ContinuousZpSet.{0} p where
  obj := discreteIntegralUnderlyingSet
  map {A B} f := {
    toFun := f.hom.hom
    map_vadd' := fun g x => by
      change f.hom.hom (A.obj.ρ (Multiplicative.ofAdd g) x) =
        B.obj.ρ (Multiplicative.ofAdd g) (f.hom.hom x)
      let : Module ℤ A.obj := A.obj.hV2
      let : Module ℤ B.obj := B.obj.hV2
      exact DFunLike.congr_fun (f.hom.hom.isIntertwining' (Multiplicative.ofAdd g)) x }
  map_id A := ContinuousZpSet.Hom.ext fun x => rfl
  map_comp f g := ContinuousZpSet.Hom.ext fun x => rfl

/-- The underlying set of the native invariant submodule is the fixed-point
set in the existing continuous-action model. -/
def kernelFixedEquivFixedPoints (A : DiscreteIntegralRep p) (n : ℕ) :
    kernelFixedSubmodule A.obj n ≃ fixedPoints p (discreteIntegralUnderlyingSet A) n where
  toFun x := ⟨x.val, (mem_kernelFixedSubmodule_iff A.obj n _).1 x.property⟩
  invFun x := ⟨x.val, (mem_kernelFixedSubmodule_iff A.obj n _).2 x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The abelian presheaf of native invariant submodules. Restrictions are
obtained from the existing set-valued restriction and the fixed-point
identification. -/
def discreteIntegralAbelianPresheaf (A : DiscreteIntegralRep p) :
    (WielandObj p)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj n := AddCommGrpCat.of (kernelFixedSubmodule A.obj n.unop.level)
  map {n m} f := AddCommGrpCat.ofHom {
    toFun x := (kernelFixedEquivFixedPoints A m.unop.level).symm
      ((continuousZpSetToPresheafObj p (discreteIntegralUnderlyingSet A)).map f
        (kernelFixedEquivFixedPoints A n.unop.level x))
    map_zero' := by
      apply Subtype.ext
      change A.obj.ρ (Multiplicative.ofAdd ((f.unop.toFun 0).val : ℤ_[p])) 0 = 0
      exact map_zero _
    map_add' x y := by
      apply Subtype.ext
      change A.obj.ρ (Multiplicative.ofAdd ((f.unop.toFun 0).val : ℤ_[p])) (x.val + y.val) =
        A.obj.ρ (Multiplicative.ofAdd ((f.unop.toFun 0).val : ℤ_[p])) x.val +
        A.obj.ρ (Multiplicative.ofAdd ((f.unop.toFun 0).val : ℤ_[p])) y.val
      exact map_add _ _ _ }
  map_id n := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    apply (kernelFixedEquivFixedPoints A n.unop.level).injective
    change (kernelFixedEquivFixedPoints A n.unop.level)
      ((kernelFixedEquivFixedPoints A n.unop.level).symm
        ((continuousZpSetToPresheafObj p (discreteIntegralUnderlyingSet A)).map (𝟙 n)
          (kernelFixedEquivFixedPoints A n.unop.level x))) = _
    simp
  map_comp {l m n} f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    apply (kernelFixedEquivFixedPoints A n.unop.level).injective
    change (kernelFixedEquivFixedPoints A n.unop.level)
      ((kernelFixedEquivFixedPoints A n.unop.level).symm
        ((continuousZpSetToPresheafObj p (discreteIntegralUnderlyingSet A)).map (f ≫ g)
          (kernelFixedEquivFixedPoints A l.unop.level x))) =
      (kernelFixedEquivFixedPoints A n.unop.level)
        ((kernelFixedEquivFixedPoints A n.unop.level).symm
          ((continuousZpSetToPresheafObj p (discreteIntegralUnderlyingSet A)).map g
            (kernelFixedEquivFixedPoints A m.unop.level
              ((kernelFixedEquivFixedPoints A m.unop.level).symm
                ((continuousZpSetToPresheafObj p (discreteIntegralUnderlyingSet A)).map f
                  (kernelFixedEquivFixedPoints A l.unop.level x))))))
    simp

/-- The restriction on invariant submodules is the actual lifted translation. -/
@[simp]
theorem discreteIntegralAbelianPresheaf_map_val (A : DiscreteIntegralRep p)
    {n m : (WielandObj p)ᵒᵖ} (f : n ⟶ m) (x : (discreteIntegralAbelianPresheaf A).obj n) :
    ((discreteIntegralAbelianPresheaf A).map f x).val =
      A.obj.ρ (Multiplicative.ofAdd ((f.unop.toFun 0).val : ℤ_[p])) x.val := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the abelian structure gives the existing continuous-set presheaf. -/
def discreteIntegralAbelianPresheafForgetIso (A : DiscreteIntegralRep p) :
    discreteIntegralAbelianPresheaf A ⋙ forget AddCommGrpCat ≅
      continuousZpSetToPresheafObj p (discreteIntegralUnderlyingSet A) :=
  NatIso.ofComponents (fun n => (kernelFixedEquivFixedPoints A n.unop.level).toIso) (by
    intro n m f
    ext x
    apply Subtype.ext
    rfl)

/-- The actual invariant-submodule presheaf is an abelian sheaf. -/
theorem isSheaf_discreteIntegralAbelianPresheaf (A : DiscreteIntegralRep p) :
    Presheaf.IsSheaf (wielandTopology p) (discreteIntegralAbelianPresheaf A) := by
  apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)).2
  exact (Presheaf.isSheaf_of_iso_iff (discreteIntegralAbelianPresheafForgetIso A)).2
    (isSheaf_continuousZpSetToPresheafObj p (discreteIntegralUnderlyingSet A))

set_option backward.isDefEq.respectTransparency false in
/-- The actual morphism of invariant-submodule presheaves induced by a
continuous coefficient intertwiner. -/
def discreteIntegralAbelianPresheafMap {A B : DiscreteIntegralRep p} (f : A ⟶ B) :
    discreteIntegralAbelianPresheaf A ⟶ discreteIntegralAbelianPresheaf B where
  app n := AddCommGrpCat.ofHom {
    toFun x := ⟨f.hom.hom x.val, (mem_kernelFixedSubmodule_iff B.obj n.unop.level _).2
      fun g hg => by
        have he := ((discreteIntegralToContinuousSet p).map f).map_vadd' g x.val
        change f.hom.hom (A.obj.ρ (Multiplicative.ofAdd g) x.val) =
          B.obj.ρ (Multiplicative.ofAdd g) (f.hom.hom x.val) at he
        rw [(mem_kernelFixedSubmodule_iff A.obj n.unop.level _).1 x.property g hg] at he
        exact he.symm⟩
    map_zero' := Subtype.ext (map_zero _)
    map_add' _ _ := Subtype.ext (map_add _ _ _) }
  naturality {n m} h := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    apply Subtype.ext
    change f.hom.hom (A.obj.ρ (Multiplicative.ofAdd ((h.unop.toFun 0).val : ℤ_[p])) x.val) =
      B.obj.ρ (Multiplicative.ofAdd ((h.unop.toFun 0).val : ℤ_[p])) (f.hom.hom x.val)
    exact ((discreteIntegralToContinuousSet p).map f).map_vadd' _ _

set_option backward.isDefEq.respectTransparency false in
/-- The actual coefficient functor to abelian sheaves on the ordinary site. -/
def discreteIntegralToAbelianSheaf (p : ℕ) [Fact p.Prime] :
    DiscreteIntegralRep p ⥤ Sheaf (wielandTopology p) AddCommGrpCat.{0} where
  obj A := ⟨discreteIntegralAbelianPresheaf A, isSheaf_discreteIntegralAbelianPresheaf A⟩
  map f := ⟨discreteIntegralAbelianPresheafMap f⟩
  map_id A := by
    apply Sheaf.hom_ext
    ext n x
    apply Subtype.ext
    rfl
  map_comp f g := by
    apply Sheaf.hom_ext
    ext n x
    apply Subtype.ext
    rfl

/-- On each fixed group the functor sends a morphism to its restriction. -/
@[simp]
theorem discreteIntegralToAbelianSheaf_map_val {A B : DiscreteIntegralRep p}
    (f : A ⟶ B) (n : (WielandObj p)ᵒᵖ)
    (x : ((discreteIntegralToAbelianSheaf p).obj A).obj.obj n) :
    (((discreteIntegralToAbelianSheaf p).map f).hom.app n x).val = f.hom.hom x.val := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The natural comparison between forgetting an abelian sheaf and the existing
continuous-set sheaf functor. -/
def discreteIntegralAbelianSheafForgetIso (p : ℕ) [Fact p.Prime] :
    discreteIntegralToAbelianSheaf p ⋙ sheafCompose (wielandTopology p) (forget AddCommGrpCat) ≅
      discreteIntegralToContinuousSet p ⋙ continuousZpSetToSheaf p :=
  NatIso.ofComponents (fun A =>
    { hom := ⟨(discreteIntegralAbelianPresheafForgetIso A).hom⟩
      inv := ⟨(discreteIntegralAbelianPresheafForgetIso A).inv⟩
      hom_inv_id := by
        apply Sheaf.hom_ext
        exact (discreteIntegralAbelianPresheafForgetIso A).hom_inv_id
      inv_hom_id := by
        apply Sheaf.hom_ext
        exact (discreteIntegralAbelianPresheafForgetIso A).inv_hom_id }) (by
    intro A B f
    apply Sheaf.hom_ext
    ext n x
    apply Subtype.ext
    rfl)

/-- Every discrete coefficient element belongs to a finite fixed-point submodule. -/
theorem exists_mem_kernelFixedSubmodule (A : DiscreteIntegralRep p) (x : A.obj) :
    ∃ n : ℕ, x ∈ kernelFixedSubmodule A.obj n := by
  obtain ⟨n, hn⟩ := (discreteIntegralUnderlyingSet A).exists_level_fixed x
  exact ⟨n, (mem_kernelFixedSubmodule_iff A.obj n x).2 hn⟩

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of discrete coefficient representations is determined by its
restrictions to the native fixed-point submodules. -/
instance discreteIntegralToAbelianSheaf_faithful (p : ℕ) [Fact p.Prime] :
    (discreteIntegralToAbelianSheaf p).Faithful where
  map_injective {A B} {f g} h := by
    apply ObjectProperty.hom_ext
    apply TopRep.hom_ext
    let : Module ℤ A.obj := A.obj.hV2
    let : Module ℤ B.obj := B.obj.hV2
    apply DFunLike.ext
    intro x
    obtain ⟨n, hx⟩ := exists_mem_kernelFixedSubmodule A x
    let y : ((discreteIntegralToAbelianSheaf p).obj A).obj.obj (op ⟨n⟩) := ⟨x, hx⟩
    have he := congrArg (fun s : (discreteIntegralToAbelianSheaf p).obj A ⟶
      (discreteIntegralToAbelianSheaf p).obj B =>
        (s.hom.app (op ⟨n⟩) y).val) h
    exact he

set_option backward.isDefEq.respectTransparency false in
/-- Any morphism of invariant-submodule abelian sheaves comes from a genuine
continuous integral representation morphism. The set-sheaf equivalence gives
the equivariant function; additivity is checked after passing to a common
finite fixed submodule for the two elements. -/
instance discreteIntegralToAbelianSheaf_full (p : ℕ) [Fact p.Prime] :
    (discreteIntegralToAbelianSheaf p).Full where
  map_surjective {A B} f := by
    let F := continuousZpSetToSheaf.{0} p
    let G := discreteIntegralToContinuousSet p
    let E := discreteIntegralAbelianSheafForgetIso p
    let S := sheafCompose (wielandTopology p) (forget AddCommGrpCat.{0})
    let : F.Full := inferInstanceAs (wielandSheafEquivContinuousZpSet.{0} p).inverse.Full
    let η : F.obj (G.obj A) ⟶ F.obj (G.obj B) :=
      E.inv.app A ≫ S.map f ≫ E.hom.app B
    let ψ : G.obj A ⟶ G.obj B := F.preimage η
    have hψ := F.map_preimage η
    have hval (n : ℕ) (x : ((discreteIntegralToAbelianSheaf p).obj A).obj.obj (op ⟨n⟩)) :
        ψ.toFun x.val = (f.hom.app (op ⟨n⟩) x).val := by
      have he := congrArg (fun s : F.obj (G.obj A) ⟶ F.obj (G.obj B) =>
        (s.hom.app (op ⟨n⟩) (kernelFixedEquivFixedPoints A n x)).val) hψ
      exact he
    let χ : A.obj →+ B.obj := {
      toFun := ψ.toFun
      map_zero' := by
        have hz := hval 0 0
        rw [map_zero] at hz
        exact hz
      map_add' x y := by
        obtain ⟨m, hm⟩ := exists_mem_kernelFixedSubmodule A x
        obtain ⟨n, hn⟩ := exists_mem_kernelFixedSubmodule A y
        let x' : ((discreteIntegralToAbelianSheaf p).obj A).obj.obj (op ⟨max m n⟩) :=
          ⟨x, kernelFixedSubmodule_mono A.obj (Nat.le_max_left m n) hm⟩
        let y' : ((discreteIntegralToAbelianSheaf p).obj A).obj.obj (op ⟨max m n⟩) :=
          ⟨y, kernelFixedSubmodule_mono A.obj (Nat.le_max_right m n) hn⟩
        have hxy := hval (max m n) (x' + y')
        rw [map_add] at hxy
        exact hxy.trans (congrArg₂ (· + ·) (hval (max m n) x').symm (hval (max m n) y').symm) }
    let : Module ℤ A.obj := A.obj.hV2
    let : Module ℤ B.obj := B.obj.hV2
    let : DiscreteTopology A.obj := A.property.1
    let L : A.obj →L[ℤ] B.obj := {
      toLinearMap := {
        toFun := χ
        map_add' := map_add χ
        map_smul' r x := by
          change χ (A.obj.hV2.smul r x) = B.obj.hV2.smul r (χ x)
          rw [int_smul_eq_zsmul A.obj.hV2, int_smul_eq_zsmul B.obj.hV2, map_zsmul] }
      cont := continuous_of_discreteTopology }
    let t : A ⟶ B := ObjectProperty.homMk (TopRep.ofHom {
      toContinuousLinearMap := L
      isIntertwining' g := by
        ext x
        exact ψ.map_vadd' g.toAdd x })
    refine ⟨t, ?_⟩
    apply Sheaf.hom_ext
    ext n x
    apply Subtype.ext
    exact hval n.unop.level x

end HigherToposTheory.WielandProfiniteSite
