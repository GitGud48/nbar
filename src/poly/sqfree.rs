use super::Poly;

impl Poly {
    //Yun's square-free decomposition
    pub fn square_free_decomposition(&self) -> Vec<(Self, usize)> {
        if self.is_zero() {
            return Vec::new();
        }

        let f = self.primitive_part();
        let df = f.derivative();

        let mut a = Vec::new();
        a.push((Self::gcd(&f, &df), 0));
        let mut b = Self::div_exact(&f, &a[0].0).unwrap();
        let mut c = Self::div_exact(&df, &a[0].0).unwrap();
        let mut i = 1;
        while !b.is_one() {
            let d = &c - b.derivative();
            a.push((Self::gcd(&b, &d), i));
            b = Self::div_exact(&b, &a[i].0).unwrap();
            c = Self::div_exact(&d, &a[i].0).unwrap();
            i += 1;
        }
        a.retain(|x| x.1 != 0 && !x.0.is_one());
        a
    }

    pub fn square_free_part(&self) -> Self {
        if self.is_zero() {
            return Self::zero();
        }

        let f = self.primitive_part();
        let df = f.derivative();
        Self::div_exact(&f, &Self::gcd(&f, &df)).unwrap()
    }

    pub fn is_square_free(&self) -> bool {
        Self::gcd(self,&self.derivative()).degree() == Some(1)
    }
}
